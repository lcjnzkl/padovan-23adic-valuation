module
public import Padovan.Transition
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section
namespace Padovan.LocalHeight
open Matrix Transition

private theorem binomial_lift {R : Type*} [CommRing R] (a : R) (s u : Nat) :
    ∃ y : R, (1+(8 : ℤ) • a)^(2^s*u) =
      1 + (8*2^s : ℤ) • ((u : ℤ) • a + (4 : ℤ) • y) := by
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
  have h (j : Nat) : ∃ v : R, (1+8*a)^(2^j) = 1+8*2^j*(a+4*v) := by
    induction j with
    | zero => exact ⟨0, by ring⟩
    | succ j ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨v+2^j*(a+4*v)^2, ?_⟩
      rw [pow_succ 2 j, pow_mul, hv, pow_succ]; ring
  obtain ⟨v, hv⟩ := h s
  rw [pow_mul, hv]
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ u ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w+v+2*2^s*((u:R)*a+4*w)*(a+4*v), ?_⟩
    rw [pow_succ, hw, Nat.cast_succ]; ring

def C (d : Bool) : Mat := fun i j => ((M d ^ 28) i j - (1 : Mat) i j)/8

private theorem exact28 (d : Bool) : M d ^ 28 = 1+(8 : ℤ) • C d := by
  cases d <;> decide +kernel

private theorem power_mat (d : Bool) (s u : Nat) :
    ∃ y : Mat, M d ^ (28*(2^s*u)) =
      1+(8*2^s : ℤ) • ((u : ℤ) • C d+(4 : ℤ) • y) := by
  obtain ⟨p, hp⟩ := binomial_lift (Polynomial.X : Polynomial ℤ) s u
  refine ⟨Polynomial.aeval (C d) p, ?_⟩
  rw [pow_mul, exact28]
  simpa only [map_pow, map_add, map_one, map_zsmul, Polynomial.aeval_X] using
    congrArg (Polynomial.aeval (C d)) hp

def slope (d : Bool) (r : Fin 28) : Int := (C d *ᵥ vec (state (-(r.val : Int)))) 0

private theorem base_classes : ∀ (d : Bool) (r : Fin 28),
    P (-(r.val : Int)) % 8 ≠ 0 ∨ (P (-(r.val : Int)) = 0 ∧ slope d r % 4 ≠ 0) := by
  decide +kernel

private theorem linear_term (d : Bool) (r : Fin 28) (s u : Nat) :
    ∃ y : Int, P (shift d (28*(2^s*u)) (-(r.val : Int))) =
      P (-(r.val : Int)) + (8*2^s : Int)*((u : Int)*slope d r+4*y) := by
  obtain ⟨w, hw⟩ := power_mat d s u
  refine ⟨(w *ᵥ vec (state (-(r.val : Int)))) 0, ?_⟩
  have hn := congrFun (shift_vec d (28*(2^s*u)) (-(r.val : Int))) 0
  rw [hw] at hn
  simp only [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply] at hn
  exact hn

private theorem odd_mod {u : Nat} (hu : Odd u) {w : Int} (hw : w % 4 ≠ 0) :
    ((u : Int)*w)%4 ≠ 0 := by
  have h₂ : u%2 = 1 := Nat.odd_iff.mp hu
  have hh : (u : Int)%4 = 1 ∨ (u : Int)%4 = 3 := by omega
  have ww : w%4 = 1 ∨ w%4 = 2 ∨ w%4 = 3 := by omega
  rw [Int.mul_emod]
  rcases hh with h | h <;> rcases ww with g | g | g <;> simp [h,g]

private theorem on_branch (d : Bool) (r : Fin 28) (t k : Nat)
    (hn : P (shift d (28*t) (-(r.val : Int))) ≠ 0)
    (hd : (2 : Int)^k ∣ P (shift d (28*t) (-(r.val : Int)))) :
    2^k ≤ max 4 (16*t) := by
  by_cases ht : t = 0
  · subst t
    have hb := base_classes d r
    simp [shift] at hn hd
    have h8 : P (-(r.val : Int)) % 8 ≠ 0 := hb.resolve_right (fun h => hn h.1)
    have hk : k ≤ 2 := by
      by_contra! hk
      exact h8 (Int.emod_eq_zero_of_dvd ((pow_dvd_pow (2 : Int) hk : (2:Int)^3 ∣ 2^k).trans hd))
    exact (Nat.pow_le_pow_right (by decide) hk).trans (le_max_left _ _)
  obtain ⟨s,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd ht
  obtain ⟨y,hy⟩ := linear_term d r s u
  rw [hy] at hd
  rcases base_classes d r with hb | ⟨h0,hw⟩
  · have hk : k ≤ 2 := by
      by_contra! hk
      have h8 := Int.emod_eq_zero_of_dvd (((pow_dvd_pow (2 : Int) hk : (2:Int)^3 ∣ 2^k)).trans hd)
      rw [mul_assoc] at h8
      omega
    exact (Nat.pow_le_pow_right (by decide) hk).trans (le_max_left _ _)
  · have hk : k ≤ s+4 := by
      by_contra! hk
      rw [h0, zero_add] at hd
      have hx := (pow_dvd_pow (2 : Int) (show s+5 ≤ k by omega)).trans hd
      rw [pow_add, show (2 : Int)^5 = 8*4 by decide] at hx
      rw [show (2 : Int)^s*(8*4) = (8*2^s)*4 by ring] at hx
      have hh : (4:Int) ∣ (u:Int)*slope d r+4*y := (mul_dvd_mul_iff_left (by positivity)).mp hx
      have hm := odd_mod hu hw
      obtain ⟨z, hz⟩ := hh
      omega
    have hu' : 1 ≤ u := by obtain ⟨a,ha⟩ := hu; omega
    calc
      2^k ≤ 2^(s+4) := Nat.pow_le_pow_right (by decide) hk
      _ = 16*2^s := by rw [pow_add]; ring
      _ ≤ 16*(2^s*u) := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (16*2^s) hu'
      _ ≤ _ := le_max_right _ _

/-- A dyadic height bound over the entire integer axis; no valuation formula is assumed. -/
theorem two_height (n : Int) (k : Nat) (hn : P n ≠ 0) (hd : (2:Int)^k ∣ P n) :
    2^k ≤ n.natAbs+28 := by
  let r : Fin 28 := ⟨((-n)%28).toNat, by omega⟩
  let t := (n+(r.val : Int))/28
  have hr : (r.val : Int) = (-n)%28 := by dsimp [r]; omega
  have hrel : n = -(r.val : Int)+28*t := by dsimp [t]; omega
  have use' (d : Bool) (m : Nat) (he : n = shift d (28*m) (-(r.val : Int))) :
      2^k ≤ n.natAbs+28 := by
    have h := on_branch d r m k (he ▸ hn) (he ▸ hd)
    apply h.trans
    have habs := Int.le_natAbs (a := n)
    have hneg := Int.le_natAbs (a := -n)
    rw [Int.natAbs_neg] at hneg
    have := r.isLt
    cases d <;> simp [shift] at he <;> omega
  by_cases ht : 0 ≤ t
  · apply use' false t.toNat
    simp [shift, Int.toNat_of_nonneg ht, hrel.symm]
  · apply use' true (-t).toNat
    simp [shift, Int.toNat_of_nonneg (show 0 ≤ -t by omega)]
    omega

end Padovan.LocalHeight
