module
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Padovan

structure State where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

def fwd (s : State) : State := ⟨s.b, s.c, s.a + s.b⟩
def back (s : State) : State := ⟨s.c - s.a, s.a, s.b⟩
def start : State := ⟨1, 1, 1⟩

@[simp] theorem fwd_back (s : State) : fwd (back s) = s := by
  cases s; simp [fwd, back]

@[simp] theorem back_fwd (s : State) : back (fwd s) = s := by
  cases s; simp [fwd, back]

def state : Int → State
  | .ofNat k => fwd^[k] start
  | .negSucc k => back^[k + 1] start

def P (n : Int) : Int := (state n).a

def index (negative : Bool) (k : Nat) : Int := if negative then -(k : Int) else k
def step (negative : Bool) : State → State := if negative then back else fwd

theorem state_succ (n : Int) : state (n + 1) = fwd (state n) := by
  cases n with
  | ofNat k => exact Function.iterate_succ_apply' fwd k start
  | negSucc k =>
    cases k with
    | zero => decide
    | succ k =>
      change back^[k + 1] start = fwd (back^[k + 2] start)
      rw [Function.iterate_succ_apply' back (k + 1), fwd_back]

theorem index_succ (d : Bool) (k : Nat) :
    state (index d (k+1)) = step d (state (index d k)) := by
  cases d with
  | false => exact state_succ k
  | true =>
    simp only [index, step, ite_true]
    have h := congrArg back (state_succ (-((k+1 : Nat) : Int)))
    rw [back_fwd, show -((k+1 : Nat) : Int) + 1 = -(k : Int) by omega] at h
    exact h.symm

theorem recurrence (n : Int) : P (n + 3) = P (n + 1) + P n := by
  rw [show n + 3 = n + 1 + 1 + 1 by omega]
  simp only [P, state_succ, fwd]
  exact add_comm _ _

theorem initial : P 0 = 1 ∧ P 1 = 1 ∧ P 2 = 1 := by decide

def factorialProduct (ms : List Nat) : Nat := (ms.map Nat.factorial).prod

@[simp] theorem factorialProduct_nil : factorialProduct [] = 1 := rfl
@[simp] theorem factorialProduct_cons (m : Nat) (ms : List Nat) :
    factorialProduct (m :: ms) = m.factorial * factorialProduct ms := rfl

end Padovan
