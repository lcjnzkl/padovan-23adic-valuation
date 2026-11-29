module
public import Padovan.Transition
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace Padovan.Prime23
open Matrix Transition

private def D : Mat := M false ^ 22 - 1
private def B : Mat := fun i j => ((M false ^ 506) i j - (1 : Mat) i j)/23
private def sqQuot : Mat := fun i j => (D^2) i j / 23
private def ell (s : State) : Int := 16*s.a+13*s.b+22*s.c

private theorem unit_add {c w : Int} (hc : ¬23 ∣ c) (hw : ¬23 ∣ w) (y : Int) :
    ¬23 ∣ c*w+23*y := by
  rintro ⟨a,ha⟩
  have h : (23:Int) ∣ c*w := ⟨a-y, by linarith⟩
  have hp : Prime (23:Int) := Int.prime_iff_natAbs_prime.mpr (by decide)
  exact (hp.dvd_mul.mp h).elim hc hw

private theorem ell_unit (n : Int) : ¬23 ∣ ell (state n) := by
  have h (d : Bool) (k : Nat) : ¬23 ∣ ell (state (index d k)) := by
    induction k with
    | zero => cases d <;> decide
    | succ k ih =>
      rw [index_succ]
      let s := state (index d k)
      change ¬23 ∣ ell (step d s)
      cases d with
      | false =>
        rw [show ell (step false s)=10*ell s +23*(-6*s.a-4*s.b-9*s.c) by dsimp [step,ell,fwd]; ring]
        exact unit_add (by decide) ih _
      | true =>
        rw [show ell (step true s)=7*ell s +23*(-5*s.a-3*s.b-6*s.c) by dsimp [step,ell,back]; ring]
        exact unit_add (by decide) ih _
  cases n with
  | ofNat k => exact h false k
  | negSucc k => exact h true (k+1)

private def sameRow (m : Mat) : Prop := ∀ i : Fin 3,
  m 0 i = ![16,13,22] i + 23*(m 0 i / 23)
private instance (m : Mat) : Decidable (sameRow m) := by unfold sameRow; infer_instance

private theorem row_unit {m : Mat} (hc : sameRow m) (n : Int) :
    ¬23 ∣ (m *ᵥ vec (state n)) 0 := by
  let s := state n
  let y := (m 0 0/23)*s.a+(m 0 1/23)*s.b+(m 0 2/23)*s.c
  have eqn : (m *ᵥ vec s) 0 = 1*ell s+23*y := by
    simp only [mulVec, dotProduct, Fin.sum_univ_three]
    change m 0 0*s.a + m 0 1*s.b + m 0 2*s.c = _
    dsimp only [ell,y]
    have h0 : m 0 0 = 16+23*(m 0 0/23) := hc 0
    have h1 : m 0 1 = 13+23*(m 0 1/23) := hc 1
    have h2 : m 0 2 = 22+23*(m 0 2/23) := hc 2
    linear_combination s.a*h0+s.b*h1+s.c*h2
  exact eqn ▸ unit_add (by decide) (ell_unit n) y

set_option maxRecDepth 12000 in
private theorem matrix_data : sameRow D ∧ sameRow B ∧ D^2 = (23:ℤ) • sqQuot ∧
    M false^506 = 1+(23:ℤ) • B := by decide +kernel

private theorem taylor {R : Type*} [CommRing R] (a : R) (n : Nat) :
    ∃ y : R, (1+a)^n = 1+n*a+(n.choose 2:R)*a^2+a^3*y := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨(n.choose 2:R)+(1+a)*w, ?_⟩
    rw [pow_succ,hw,Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast; ring

private theorem first_power (u : Nat) :
    ∃ w : Mat, M false^(22*u)=1+(u:ℤ) • D+(23:ℤ) • w := by
  let X := (Polynomial.X : Polynomial ℤ)
  obtain ⟨w,hw⟩ := taylor X u
  have hh : (1+X)^u = 1+(u:ℤ) • X+X^2*((u.choose 2 : Polynomial ℤ)+X*w) := by
    rw [hw]; simp only [zsmul_eq_mul, Int.cast_natCast]; ring
  let f := Polynomial.aeval D (R := ℤ)
  have hD : M false^22 = 1+D := by simp [D]
  rw [pow_mul,hD]
  have he := congrArg f hh
  simp only [f,X,map_pow,map_add,map_one,map_mul,map_zsmul,Polynomial.aeval_X] at he
  rw [matrix_data.2.2.1, smul_mul_assoc] at he
  exact ⟨_,he⟩

private theorem higher_poly {R : Type*} [CommRing R] (a : R) (s u : Nat) :
    ∃ y : R, (1+(23:ℤ) • a)^(23^s*u) =
      1+(23*23^s:ℤ) • ((u:ℤ) • a+(23:ℤ) • y) := by
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
  have h (i : Nat) : ∃ v : R, (1+23*a)^(23^i) = 1+23*23^i*(a+23*v) := by
    induction i with
    | zero => exact ⟨0,by ring⟩
    | succ i ih =>
      obtain ⟨v,hv⟩ := ih
      let t := a+23*v
      obtain ⟨w,hw⟩ := taylor (23*23^i*t) 23
      refine ⟨v+11*23^i*t^2+(23^i)^2*t^3*w, ?_⟩
      rw [pow_succ 23 i,pow_mul,hv,hw]
      norm_num [show Nat.choose 23 2 = 253 by decide]
      dsimp [t]; ring
  obtain ⟨v,hv⟩ := h s
  rw [pow_mul,hv]
  induction u with
  | zero => exact ⟨0,by simp⟩
  | succ u ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w+v+23^s*((u:R)*a+23*w)*(a+23*v),?_⟩
    rw [pow_succ,hw,Nat.cast_succ]; ring

private theorem higher_power (s u : Nat) : ∃ y : Mat,
    M false^(506*(23^s*u)) = 1+(23*23^s:ℤ) • ((u:ℤ) • B+(23:ℤ) • y) := by
  obtain ⟨w,hw⟩ := higher_poly (Polynomial.X : Polynomial ℤ) s u
  refine ⟨Polynomial.aeval B w,?_⟩
  rw [pow_mul,matrix_data.2.2.2]
  simpa only [map_pow,map_add,map_one,map_zsmul,Polynomial.aeval_X] using
    congrArg (Polynomial.aeval B) hw

private theorem difference (n : Int) (s u : Nat) (hu : ¬23 ∣ u) :
    ∃ w : Int, ¬23 ∣ w ∧ P (n+22*((23:Int)^s*u))-P n = (23:Int)^s*w := by
  have hu' : ¬(23:Int) ∣ (u:Int) := by exact_mod_cast hu
  cases s with
  | zero =>
    obtain ⟨y,hy⟩ := first_power u
    have he := congrFun (shift_vec false (22*u) n) 0
    rw [hy] at he
    simp only [add_mulVec,one_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply] at he
    let w := (u:Int)*(D *ᵥ vec (state n)) 0+23*(y *ᵥ vec (state n)) 0
    refine ⟨w,unit_add hu' (row_unit matrix_data.1 n) _,?_⟩
    change P (n+((22*u : Nat):Int)) = P n+(u:Int)*(D *ᵥ vec (state n)) 0+23*(y *ᵥ vec (state n)) 0 at he
    simp only [pow_zero,one_mul]
    push_cast at he
    dsimp [w]; linarith
  | succ s =>
    obtain ⟨y,hy⟩ := higher_power s u
    have he := congrFun (shift_vec false (506*(23^s*u)) n) 0
    rw [hy] at he
    simp only [add_mulVec,one_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply] at he
    let w := (u:Int)*(B *ᵥ vec (state n)) 0+23*(y *ᵥ vec (state n)) 0
    refine ⟨w,unit_add hu' (row_unit matrix_data.2.1 n) _,?_⟩
    change P (n+((506*(23^s*u) : Nat):Int)) = P n+(23*23^s)*w at he
    push_cast at he
    rw [pow_succ', show n+22*(23*23^s*(u:Int)) = n+506*(23^s*(u:Int)) by ring]
    linarith

private theorem exponent_test {w : Int} (hw : ¬23 ∣ w) (s k : Nat) :
    (23:Int)^k ∣ 23^s*w ↔ k ≤ s := by
  refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_left (pow_dvd_pow _ h) _⟩
  by_contra! hk
  have hh := (pow_dvd_pow (23:Int) (show s+1 ≤ k by omega)).trans h
  rw [pow_succ] at hh
  exact hw ((mul_dvd_mul_iff_left (by positivity)).mp hh)

private theorem forward (n : Int) (h k : Nat) :
    (23:Int)^k ∣ P (n+22*h)-P n ↔ (23:Int)^k ∣ (h:Int) := by
  by_cases h0 : h = 0
  · simp [h0]
  obtain ⟨s,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 23 (by decide)
  obtain ⟨w,hw,he⟩ := difference n s u hu
  push_cast
  rw [he, exponent_test hw, exponent_test (by exact_mod_cast hu : ¬(23:Int) ∣ (u:Int))]

/-- Exact difference law at every precision on each branch, including signed indices. -/
theorem branch_congr (j t u : Int) (k : Nat) :
    (23:Int)^k ∣ P (j+22*t)-P (j+22*u) ↔ (23:Int)^k ∣ t-u := by
  have ordered (a b : Int) (hab : a ≤ b) :
      (23:Int)^k ∣ P (j+22*b)-P (j+22*a) ↔ (23:Int)^k ∣ b-a := by
    have hh := forward (j+22*a) (b-a).toNat k
    rw [Int.toNat_of_nonneg (by omega), show j+22*a+22*(b-a) = j+22*b by ring] at hh
    exact hh
  rcases le_total u t with h | h
  · exact ordered _ _ h
  · rw [← neg_sub (P (j+22*u)) (P (j+22*t)), ← neg_sub u t, dvd_neg, dvd_neg]
    exact ordered _ _ h

end Padovan.Prime23
