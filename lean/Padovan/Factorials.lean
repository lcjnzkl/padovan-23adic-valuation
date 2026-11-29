module
public import Padovan.Basic

@[expose] public section
namespace Padovan

def nonunits (ms : List Nat) : List Nat := ms.filter (2 ≤ ·)

theorem product_nonunits (ms : List Nat) :
    factorialProduct (nonunits ms) = factorialProduct ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    by_cases hm : 2 ≤ m
    · simpa [nonunits, hm] using congrArg (m.factorial * ·) ih
    · have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> simpa [nonunits] using ih

theorem product_pos (ms : List Nat) : 0 < factorialProduct ms := by
  induction ms with
  | nil => decide
  | cons a l ih => exact Nat.mul_pos (Nat.factorial_pos _) ih

theorem factor_dvd {m : Nat} {ms : List Nat} (hm : m ∈ ms) :
    m.factorial ∣ factorialProduct ms := by
  induction ms with
  | nil => simp at hm
  | cons a l ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

theorem twoPower_dvd (ms : List Nat) (h : ∀ m ∈ ms, 2 ≤ m) :
    2^ms.length ∣ factorialProduct ms := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.length_cons, pow_succ', factorialProduct_cons]
    exact Nat.mul_dvd_mul (Nat.dvd_factorial (by decide) (h m (by simp)))
      (ih fun a ha => h a (by simp [ha]))

theorem product_dvd_power (ms : List Nat) (k : Nat) (h : ∀ m ∈ ms, m ≤ k) :
    factorialProduct ms ∣ k.factorial ^ ms.length := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.length_cons, pow_succ', factorialProduct_cons]
    exact Nat.mul_dvd_mul (Nat.factorial_dvd_factorial (h m (by simp)))
      (ih fun a ha => h a (by simp [ha]))

def candidates (fuel x : Nat) : Bool :=
  match fuel with
  | 0 => x == 1
  | k + 1 => x == 1 || (List.range 16).any fun i =>
    let f := (i + 2).factorial
    x % f == 0 && candidates k (x / f)

theorem candidates_complete {ms : List Nat} {fuel : Nat} (hlen : ms.length ≤ fuel)
    (h : ∀ m ∈ ms, 2 ≤ m ∧ m ≤ 17) :
    candidates fuel (factorialProduct ms) = true := by
  induction fuel generalizing ms with
  | zero =>
    have := List.length_eq_zero_iff.mp (show ms.length = 0 by omega)
    subst ms; decide
  | succ k ih =>
    cases ms with
    | nil => simp [candidates]
    | cons m ms =>
      obtain ⟨hm, hm'⟩ := h m (by simp)
      simp only [candidates, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
      right
      refine ⟨m - 2, List.mem_range.mpr (by omega), ?_, ?_⟩
      all_goals rw [show m - 2 + 2 = m by omega, factorialProduct_cons]
      · simp
      · rw [Nat.mul_div_cancel_left _ (Nat.factorial_pos m)]
        exact ih (by simpa using hlen) (fun a ha => h a (by simp [ha]))

def cap : Nat := (Nat.factorial 17)^15

theorem sieve_complete (ms : List Nat) (hmod : ¬ 65536 ∣ factorialProduct ms) :
    factorialProduct ms ∣ cap ∧ candidates 15 (factorialProduct ms) = true := by
  let l := nonunits ms
  have he : factorialProduct l = factorialProduct ms := product_nonunits _
  have hlo (a) (ha : a ∈ l) : 2 ≤ a := by simpa using (List.mem_filter.mp ha).2
  have hhi (a) (ha : a ∈ l) : a ≤ 17 := by
    by_contra! h
    apply hmod
    rw [← he]
    exact dvd_trans (show 65536 ∣ Nat.factorial 18 by decide)
      (dvd_trans (Nat.factorial_dvd_factorial h) (factor_dvd ha))
  have hlen : l.length ≤ 15 := by
    by_contra! h
    apply hmod
    rw [← he]
    exact dvd_trans (show 2^16 ∣ 2^l.length from pow_dvd_pow _ h) (twoPower_dvd l hlo)
  rw [← he]
  exact ⟨dvd_trans (product_dvd_power l 17 hhi) (pow_dvd_pow _ hlen),
    candidates_complete hlen fun a ha => ⟨hlo a ha, hhi a ha⟩⟩

end Padovan
