module
public import Padovan.Prime23
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section
namespace Padovan.Prime23

abbrev Level (k : Nat) := ZMod (23^k)

private theorem cast_iff (j a b : Int) (k : Nat) :
    (P (j+22*a) : Level k) = (P (j+22*b) : Level k) ↔ (a : Level k) = (b : Level k) := by
  simpa only [ZMod.intCast_eq_intCast_iff_dvd_sub,Nat.cast_pow,Nat.cast_ofNat] using
    branch_congr j b a k

def atLevel (j : Int) (k : Nat) (a : Level k) : Level k := (P (j+22*(a.val:Int)) : Level k)

theorem at_int (j t : Int) (k : Nat) :
    atLevel j k (t : Level k) = (P (j+22*t) : Level k) := by
  apply (cast_iff j _ t k).mpr
  simp

theorem level_bijective (j : Int) (k : Nat) : Function.Bijective (atLevel j k) := by
  apply Finite.injective_iff_bijective.mp
  intro a b h
  simpa using (cast_iff j (a.val:Int) (b.val:Int) k).mp h

def reduce (k : Nat) : Level (k+1) →+* Level k := ZMod.castHom (pow_dvd_pow 23 (by omega)) _

private theorem compatible (j : Int) (k : Nat) (a : Level (k+1)) :
    reduce k (atLevel j (k+1) a) = atLevel j k (reduce k a) := by
  obtain ⟨t, rfl⟩ : ∃ t : Int, (t : Level (k+1)) = a := ⟨a.val, by simp⟩
  rw [at_int,map_intCast,map_intCast,at_int]

/-- An explicit inverse-limit model of the 23-adic integers. -/
def Tower := {x : (k : Nat) → Level k // ∀ k, reduce k (x (k+1)) = x k}

def ofInt (t : Int) : Tower := ⟨fun _ => t, fun _ => map_intCast _ _⟩

def extend (j : Int) (x : Tower) : Tower := ⟨fun k => atLevel j k (x.val k), fun k => by
  rw [compatible,x.property]⟩

theorem extends_integers (j t : Int) : extend j (ofInt t) = ofInt (P (j+22*t)) := by
  apply Subtype.ext; funext k; exact at_int j t k

theorem same_digits (j : Int) (x y : Tower) (k : Nat) :
    (extend j x).val k = (extend j y).val k ↔ x.val k = y.val k := (level_bijective j k).1.eq_iff

theorem tower_bijective (j : Int) : Function.Bijective (extend j) := by
  constructor
  · intro x y h
    apply Subtype.ext; funext k
    exact (same_digits j x y k).mp (congrArg (fun t : Tower => t.val k) h)
  · intro y
    choose x hx using fun k => (level_bijective j k).2 (y.val k)
    have compat (k : Nat) : reduce k (x (k+1)) = x k := by
      apply (level_bijective j k).1
      rw [← compatible,hx,y.property,hx]
    exact ⟨⟨x,compat⟩, Subtype.ext (funext hx)⟩

noncomputable def root (j : Int) : Tower := ((tower_bijective j).2 (ofInt 0)).choose

theorem root_digits (j t : Int) (k : Nat) :
    (23:Int)^k ∣ P (j+22*t) ↔ (ofInt t).val k = (root j).val k := by
  rw [← same_digits j, extends_integers, show extend j (root j) = ofInt 0 from
    ((tower_bijective j).2 (ofInt 0)).choose_spec]
  simpa [ofInt] using (ZMod.intCast_zmod_eq_zero_iff_dvd (P (j+22*t)) (23^k)).symm

end Padovan.Prime23
