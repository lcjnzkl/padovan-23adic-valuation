module
public import Padovan.Factorials

@[expose] public section
namespace Padovan

def rows : List (Int × Nat) := [
  (-26, 1), (-13, 1), (-12, 1), (-7, 1), (-5, 1), (-2, 1), (0, 1), (1, 1), (2, 1),
  (-10, 2), (3, 2), (4, 2), (-18, 4), (-15, 4), (6, 4), (10, 12), (-31, 16), (11, 16)]

def rowOK (n a : Int) : Bool :=
  if a ≤ 0 then true
  else if a.toNat % 65536 == 0 then false
  else cap % a.toNat != 0 || !candidates 15 a.toNat || rows.contains (n, a.toNat)

theorem rowOK_sound {n : Int} (ms : List Nat)
    (h : rowOK n (factorialProduct ms) = true) : (n, factorialProduct ms) ∈ rows := by
  have hp := (product_pos ms).ne'
  by_cases hd : 65536 ∣ factorialProduct ms
  · simp [rowOK, hp, Nat.mod_eq_zero_of_dvd hd] at h
  · obtain ⟨hc, hf⟩ := sieve_complete ms hd
    simpa [rowOK, hp, Nat.mod_eq_zero_of_dvd hc, hf,
      show factorialProduct ms % 65536 ≠ 0 from fun he => hd (Nat.dvd_of_mod_eq_zero he)] using h

def scan (d : Bool) : Nat → Nat → State → Bool
  | 0, _, _ => true
  | len+1, k, s => rowOK (index d k) s.a && scan d len (k+1) (step d s)

theorem scan_sound {d : Bool} {len k j : Nat} (hj : j < len)
    (h : scan d len k (state (index d k)) = true) :
    rowOK (index d (k+j)) (P (index d (k+j))) = true := by
  induction len generalizing k j with
  | zero => omega
  | succ len ih =>
    change (_ && _) = true at h
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h
    cases j with
    | zero => exact h0
    | succ j =>
      rw [← index_succ] at h1
      simpa only [Nat.add_right_comm k 1 j, Nat.add_assoc] using ih (by omega : j < len) h1

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem scan_pos : scan false 10001 0 start = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem scan_neg : scan true 10001 0 start = true := by decide +kernel

theorem rows_true {n : Int} {v : Nat} (h : (n, v) ∈ rows) : P n = (v : Int) := by
  have ht : rows.all (fun p => decide (P p.1 = (p.2 : Int))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ht _ h)

/-- The whole signed window, with no bound or ordering assumed on the factorial arguments. -/
theorem window_iff (n : Int) (ms : List Nat) (hn : n.natAbs ≤ 10000) :
    P n = (factorialProduct ms : Int) ↔ (n, factorialProduct ms) ∈ rows := by
  refine ⟨fun h => rowOK_sound ms (h ▸ ?_), rows_true⟩
  cases n with
  | ofNat k =>
    change k ≤ 10000 at hn
    simpa [index] using
      (scan_sound (d := false) (k := 0) (j := k) (by omega : k < 10001) scan_pos)
  | negSucc k =>
    change k+1 ≤ 10000 at hn
    change rowOK (index true (k+1)) (P (index true (k+1))) = true
    simpa only [Nat.zero_add] using
      (scan_sound (d := true) (k := 0) (j := k+1) (by omega : k+1 < 10001) scan_neg)

end Padovan
