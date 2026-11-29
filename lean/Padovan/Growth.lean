module
public import Padovan.LocalHeight
public import Padovan.Window
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Padovan.Growth

private def cost (l : List Nat) : Nat := (l.map (· / 2)).sum

private theorem half_dvd (m : Nat) : 2^(m/2) ∣ m.factorial := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 | 1 => decide
    | m+2 =>
      have ht : 2 ∣ (m+2)*(m+1) := by
        rcases (show (2 ∣ m+2) ∨ (2 ∣ m+1) by omega) with h | h
        · exact dvd_mul_of_dvd_left h _
        · exact dvd_mul_of_dvd_right h _
      rw [show (m+2)/2 = m/2+1 by omega, pow_succ', Nat.factorial_succ, Nat.factorial_succ,
        ← Nat.mul_assoc]
      exact Nat.mul_dvd_mul ht (ih m (by omega))

private theorem cost_dvd (l : List Nat) : 2^(cost l) ∣ factorialProduct l := by
  induction l with
  | nil => decide
  | cons m ms ih =>
    change 2^(m/2+cost ms) ∣ m.factorial * factorialProduct ms
    rw [pow_add]; exact Nat.mul_dvd_mul (half_dvd m) ih

private theorem mass_le (l : List Nat) (h : ∀ a ∈ l, 2 ≤ a) : l.sum ≤ 3*cost l := by
  induction l with
  | nil => decide
  | cons m ms ih =>
    have hm := h m (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    change m + ms.sum ≤ 3*(m/2+cost ms)
    omega

private theorem fact_le {m b : Nat} (hm : m ≤ b) : m.factorial ≤ b^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul hm (ih (by omega))

private theorem prod_le (l : List Nat) (b : Nat) (h : l.sum ≤ b) :
    factorialProduct l ≤ b^l.sum := by
  induction l with
  | nil => simp
  | cons m ms ih =>
    change m.factorial * factorialProduct ms ≤ b^(m+ms.sum)
    change m+ms.sum ≤ b at h
    rw [pow_add]; exact Nat.mul_le_mul (fact_le (by omega)) (ih (by omega))

theorem budget {n : Int} {ms : List Nat} (h : P n = (factorialProduct ms : Int)) :
    ∃ a : Nat, 2^a ≤ n.natAbs+28 ∧ ∀ b : Nat, 3*a ≤ b → 0 < b →
      factorialProduct ms ≤ b^(3*a) := by
  let l := nonunits ms
  have he : factorialProduct l = factorialProduct ms := product_nonunits _
  have ha := cost_dvd l
  rw [he] at ha
  have hl := mass_le l (fun m hm => by simpa using (List.mem_filter.mp hm).2)
  refine ⟨_, LocalHeight.two_height n (cost l) ?_ ?_, fun b hb hb' => ?_⟩
  · rw [h]; exact_mod_cast (product_pos ms).ne'
  · rw [h]; exact_mod_cast ha
  · rw [← he]
    exact (prod_le l b (hl.trans hb)).trans (Nat.pow_le_pow_right hb' hl)

private theorem ordered (x : Nat) :
    let s := state (x : Int)
    1 ≤ s.a ∧ s.a ≤ s.b ∧ s.b ≤ s.c ∧ s.c ≤ s.a+s.b := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [Nat.cast_succ, state_succ]
    dsimp only [fwd]
    obtain ⟨_, _, _, _⟩ := ih
    omega

theorem lower_pos (x : Nat) : (2 : Int)^(x/3) ≤ P x := by
  have h (q r : Nat) : (2 : Int)^q ≤ P ((3*q+r : Nat) : Int) := by
    induction q with
    | zero => simpa [P] using (ordered r).1
    | succ q ih =>
      let j := 3*q+r
      have hm : P (j : Int) ≤ P ((j : Int)+1) := by
        simpa [P, state_succ, fwd] using (ordered j).2.1
      rw [show ((3*(q+1)+r : Nat) : Int) = (j : Int)+3 by dsimp [j]; ring,
        recurrence, pow_succ]
      change (2 : Int)^q ≤ P (j : Int) at ih
      omega
  simpa only [Nat.div_add_mod] using h (x/3) (x%3)

private theorem exp_wins {k : Nat} (hk : 13 ≤ k) : 36*k*(k+1)+12 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right (k+1) (show 2 ≤ k by omega)]

/-- On every large dyadic slab the factorial product has a uniform elementary upper bound. -/
theorem slab {n : Int} {ms : List Nat} (h : P n = (factorialProduct ms : Int))
    (hx : 10000 ≤ n.natAbs) :
    factorialProduct ms < 2^(n.natAbs/12) := by
  let x := n.natAbs
  let k := x.log2
  have h0 : x ≠ 0 := by dsimp [x]; omega
  have hk : 13 ≤ k := (Nat.le_log2 h0).mpr (by change 8192 ≤ n.natAbs; omega)
  have low : 2^k ≤ x := Nat.log2_self_le h0
  have high : x < 2^(k+1) := Nat.lt_log2_self
  have wins := exp_wins hk
  obtain ⟨a, ha, hb⟩ := budget h
  change 2^a ≤ x+28 at ha
  have ha' : a ≤ k+1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+2 ≤ a by omega)
    rw [pow_succ 2 (k+1)] at this
    have : 28 ≤ 2^(k+1) := (by decide : 28 ≤ 2^13).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have small : 3*a ≤ 2^k := by nlinarith [Nat.mul_le_mul_right (k+1) hk]
  have bound := hb (2^k) small (by positivity)
  rw [← pow_mul] at bound
  apply lt_of_le_of_lt bound (Nat.pow_lt_pow_right (by decide) ?_)
  change k*(3*a) < x/12
  have := Nat.mul_le_mul_left k ha'
  have hm : 12*(k*(3*a))+12 ≤ x := by nlinarith
  omega

theorem positive_iff (x : Nat) (ms : List Nat) :
    P (x : Int) = (factorialProduct ms : Int) ↔ ((x : Int), factorialProduct ms) ∈ rows := by
  refine ⟨fun h => ?_, rows_true⟩
  by_cases hx : x ≤ 10000
  · exact (window_iff x ms hx).mp h
  · have hs := slab h (show 10000 ≤ (x : Int).natAbs by change 10000 ≤ x; omega)
    have hl := lower_pos x
    rw [h] at hl
    have hm : x/12 ≤ x/3 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    change factorialProduct ms < 2^(x/12) at hs
    norm_cast at hl
    omega

theorem moderate {n : Int} {ms : List Nat} (h : P n = (factorialProduct ms : Int))
    (hx : n.natAbs < 2^62) : factorialProduct ms < 2^1536 := by
  obtain ⟨a, ha, hb⟩ := budget h
  have ha' : a ≤ 62 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 63 ≤ a by omega)
    omega
  have hb' := hb 192 (by omega) (by decide)
  exact (hb'.trans (Nat.pow_le_pow_right (by decide) (show 3*a ≤ 192 by omega))).trans_lt
    (by decide +kernel : (192 : Nat)^192 < 2^1536)

end Padovan.Growth
