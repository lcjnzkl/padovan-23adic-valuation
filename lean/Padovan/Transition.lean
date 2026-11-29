module
public import Padovan.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Padovan.Transition
open Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ
def M : Bool → Mat
  | false => !![0,1,0; 0,0,1; 1,1,0]
  | true => !![-1,0,1; 1,0,0; 0,1,0]
def vec (s : State) : Fin 3 → ℤ := ![s.a, s.b, s.c]

private theorem step_vec (d : Bool) (s : State) :
    vec (step d s) = (M d) *ᵥ vec s := by
  cases d <;> funext i <;> fin_cases i <;>
    simp [vec, step, fwd, back, M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

def shift (d : Bool) (t : Nat) (n : Int) := if d then n-t else n+t

theorem shift_vec (d : Bool) (t : Nat) (n : Int) :
    vec (state (shift d t n)) = (M d ^ t) *ᵥ vec (state n) := by
  induction t with
  | zero => simp [shift]
  | succ t ih =>
    have h : state (shift d (t+1) n) = step d (state (shift d t n)) := by
      cases d with
      | false => simpa [shift, step, add_assoc] using state_succ (n+t)
      | true =>
        have he := congrArg back (state_succ (n-((t+1 : Nat) : ℤ)))
        rw [back_fwd, show n-((t+1 : Nat) : ℤ)+1 = n-t by omega] at he
        exact he.symm
    rw [h, step_vec, ih, pow_succ', Matrix.mulVec_mulVec]

end Padovan.Transition
