module
public import Padovan.Growth
public import Padovan.Binet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace Padovan

/-- Only the lower half of E. F. Bravo (2023), equation (3.6).
    This is a proposition used as an explicit argument, not a project axiom. -/
def Bravo36 : Prop := ∃ r : ℝ, 1 < r ∧ r^3=r+1 ∧ ∀ x : Nat, 18 ≤ x →
  r^((x:ℝ)/2-9400000000000000*Real.log (x:ℝ)) < |(P (-(x:Int)) : ℝ)|

private theorem coarse_exp {x : Nat} (hx : 2^62 ≤ x) {r : ℝ} (hr : 1 < r) (h3 : r^3=r+1) :
    (2:ℝ)^(x/12) ≤ r^((x:ℝ)/2-9400000000000000*Real.log (x:ℝ)) := by
  let k := x.log2
  have h0 : x ≠ 0 := by omega
  have hk : 62 ≤ k := (Nat.le_log2 h0).mpr hx
  have bound (j : Nat) (hj : 62 ≤ j) : 4*9400000000000000*(j+1) ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have hb := (bound k hk).trans (Nat.log2_self_le h0)
  have hb' : 4*9400000000000000*((k:ℝ)+1) ≤ x := by exact_mod_cast hb
  have hx' : (x:ℝ) ≤ (2:ℝ)^(k+1) := by exact_mod_cast (Nat.lt_log2_self (n := x)).le
  have hl := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0) hx'
  rw [Real.log_pow] at hl
  have hl₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hlog : Real.log (x:ℝ) ≤ (k:ℝ)+1 := by
    push_cast at hl
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (by positivity : 0 ≤ (k:ℝ)+1)]
  have hdiv : 12*((x/12 : Nat):ℝ) ≤ (x:ℝ) := by exact_mod_cast (show 12*(x/12) ≤ x by omega)
  calc
    (2:ℝ)^(x/12) ≤ (r^3)^(x/12) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ = r^(3*(x/12)) := (pow_mul _ _ _).symm
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hr.le
      push_cast
      linarith

set_option exponentiation.threshold 2048 in
private theorem negative_small (input : Bravo36) (x : Nat) (ms : List Nat)
    (h : P (-(x:Int)) = (factorialProduct ms : Int)) : x ≤ 10000 := by
  obtain ⟨r, h1, h3, hBravo⟩ := input
  by_contra! hx
  have habs : (-(x:Int)).natAbs = x := by simp
  have hv : |(P (-(x:Int)) : ℝ)| = (factorialProduct ms : ℝ) := by rw [h]; simp
  by_cases huge : 2^62 ≤ x
  · have lb := (coarse_exp huge h1 h3).trans_lt (hBravo x (by omega))
    rw [hv] at lb
    have ub := Growth.slab h (by omega : 10000 ≤ (-(x:Int)).natAbs)
    rw [habs] at ub
    exact (not_lt.mpr ub.le) (by exact_mod_cast lb)
  · obtain ⟨b,z,e,hb,hb6,hz,he,hzr,her,hmodel⟩ := Binet.phase_model h1 h3
    have hs := Phase.separation h1.le h3 hz he hzr her x (by omega)
    have hscale := hmodel x
    rw [hv] at hscale
    have hF := Growth.moderate h (by omega : (-(x:Int)).natAbs < 2^62)
    have hF' : (factorialProduct ms : ℝ) < 2^1536 := by exact_mod_cast hF
    have big : (2:ℝ)^1666 ≤ b^x := calc
      _ ≤ (b^6)^1666 := pow_le_pow_left₀ (by norm_num) hb6 _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ hb (by omega)
    have hbp : 0 < b^x := pow_pos (by linarith) _
    have hQ : (0:ℝ) ≤ 2*Phase.Q := by positivity
    have chain : (2:ℝ)^1666 < (2*(Phase.Q:ℝ))*(5*(2^1536+1)) := calc
      _ ≤ b^x := big
      _ < (2*(Phase.Q:ℝ))*(b^x*‖z^x-e‖) := by
        nlinarith only [mul_lt_mul_of_pos_left hs hbp]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hscale.trans (by linarith)) hQ
    have hc : (2*(Phase.Q:ℚ))*(5*(2^1536+1)) ≤ 2^1666 := by decide +kernel
    exact (not_lt.mpr (by exact_mod_cast hc)) chain

/-- Complete signed-index classification, with the published input visible in its type. -/
theorem signed_iff (input : Bravo36) (n : Int) (ms : List Nat) :
    P n = (factorialProduct ms : Int) ↔ (n, factorialProduct ms) ∈ rows := by
  cases n with
  | ofNat x => exact Growth.positive_iff x ms
  | negSucc k =>
    refine ⟨fun h => ?_, rows_true⟩
    have hx := negative_small input (k+1) ms h
    exact (window_iff (.negSucc k) ms hx).mp h

end Padovan
