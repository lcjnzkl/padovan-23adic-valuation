module
public import Padovan.Classification

@[expose] public section
namespace Padovan

/-- (value, number of 2! factors, number of 3! factors); 0! and 1! may occur freely. -/
def shapes : List (Nat × Nat × Nat) := [(1,0,0), (2,1,0), (4,2,0), (12,1,1), (16,4,0)]

private theorem small_product (ms : List Nat) (hm : ∀ a ∈ ms, a ≤ 3) :
    factorialProduct ms = 2^(ms.count 2)*6^(ms.count 3) := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    have h := hm m (by simp)
    rw [factorialProduct_cons, ih (fun a ha => hm a (by simp [ha]))]
    interval_cases m <;> simp [pow_succ, Nat.factorial_succ] <;> ring

private theorem shape_iff {n : Int} {v : Nat} (hrow : (n,v) ∈ rows) (ms : List Nat) :
    factorialProduct ms = v ↔ (∀ a ∈ ms, a ≤ 3) ∧ (v,ms.count 2,ms.count 3) ∈ shapes := by
  have htbl : rows.all (fun p => [1,2,4,12,16].contains p.2) = true := by decide
  have hv : v ∈ [1,2,4,12,16] := by simpa using List.all_eq_true.mp htbl _ hrow
  constructor
  · intro h
    have hv' : v ≤ 16 := by simp at hv; omega
    have hm (a : Nat) (ha : a ∈ ms) : a ≤ 3 := by
      have hl := Nat.le_of_dvd (product_pos ms) (factor_dvd ha)
      by_contra! hh
      have := Nat.factorial_le (show 4 ≤ a by omega)
      rw [h] at hl; change 24 ≤ a.factorial at this; omega
    have hs := (small_product ms hm).symm.trans h
    have ha : ms.count 2 < 5 := by
      by_contra! hh
      have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hh
      have hu := Nat.le_mul_of_pos_right (2^ms.count 2) (by positivity : 0 < 6^(ms.count 3))
      omega
    have hb : ms.count 3 < 2 := by
      by_contra! hh
      have ht := Nat.pow_le_pow_right (by decide : 0 < 6) hh
      have hu := Nat.le_mul_of_pos_left (6^ms.count 3) (by positivity : 0 < 2^(ms.count 2))
      omega
    have cert : ∀ (w : Fin 17) (i : Fin 5) (j : Fin 2), w.val ∈ [1,2,4,12,16] →
        2^i.val*6^j.val = w.val → (w.val,i.val,j.val) ∈ shapes := by decide +kernel
    exact ⟨hm, cert ⟨v, by omega⟩ ⟨_,ha⟩ ⟨_,hb⟩ hv hs⟩
  · rintro ⟨hm, hs⟩
    have cert : shapes.all (fun p => 2^p.2.1*6^p.2.2 == p.1) = true := by decide
    exact (small_product ms hm).trans (beq_iff_eq.mp (List.all_eq_true.mp cert _ hs))

/-- Direct reading of both columns of the solution table, including all representations. -/
theorem full_table (input : Bravo36) (n : Int) (ms : List Nat) :
    P n = (factorialProduct ms : Int) ↔ ∃ v, (n,v) ∈ rows ∧
      (∀ a ∈ ms, a ≤ 3) ∧ (v,ms.count 2,ms.count 3) ∈ shapes := by
  rw [signed_iff input]
  constructor
  · intro h; exact ⟨_,h,(shape_iff h ms).mp rfl⟩
  · rintro ⟨v,h,hm⟩; rwa [(shape_iff h ms).mpr hm]

theorem positive_table (x : Nat) (ms : List Nat) :
    P (x : Int) = (factorialProduct ms : Int) ↔ ∃ v, ((x : Int),v) ∈ rows ∧
      (∀ a ∈ ms, a ≤ 3) ∧ (v,ms.count 2,ms.count 3) ∈ shapes := by
  rw [Growth.positive_iff]
  constructor
  · intro h; exact ⟨_,h,(shape_iff h ms).mp rfl⟩
  · rintro ⟨v,h,hm⟩; rwa [(shape_iff h ms).mpr hm]

theorem two_nonunit_factorials (input : Bravo36) (n : Int) (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    P n = ((a.factorial*b.factorial : Nat) : Int) ↔
    (n ∈ [-18,-15,6] ∧ a=2 ∧ b=2) ∨ (n=10 ∧ ((a=2 ∧ b=3) ∨ (a=3 ∧ b=2))) := by
  rw [show a.factorial*b.factorial = factorialProduct [a,b] by simp, signed_iff input]
  constructor
  · intro h
    have hm := ((shape_iff h [a,b]).mp rfl).1
    have ha' := hm a (by simp)
    have hb' := hm b (by simp)
    interval_cases a <;> interval_cases b <;>
      norm_num [rows,Nat.factorial_succ] at h <;> simp <;> omega
  · rintro (⟨hn,rfl,rfl⟩ | ⟨rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩)
    · simpa [rows,Nat.factorial_succ] using hn
    · decide
    · decide

end Padovan
