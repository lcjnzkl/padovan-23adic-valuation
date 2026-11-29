module
public import Padovan.Phase
public import Padovan.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace Padovan.Binet
open ComplexConjugate

private def U (a : ℂ) := 7*a^2+a+3

private theorem identities {a b g : ℂ} (ha : a^3=a+1) (hb : b^2+a*b+a^2=1)
    (hg : g = -a-b) :
    b^3=b+1 ∧ g^3=g+1 ∧ b*g=a^2-1 ∧ U a+U b+U g=23 ∧
    U a*a+U b*b+U g*g=23 ∧ U a*a^2+U b*b^2+U g*g^2=23 ∧ U a*U b*U g=529 := by
  subst g; unfold U
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (b-a)*hb+ha
  · linear_combination (-2*a-b)*hb+ha
  · linear_combination -hb
  · linear_combination 14*hb
  · linear_combination (2-21*a)*hb+21*ha
  · linear_combination (14*a^2+14*a*b-3*a+14*b^2+20)*hb+3*ha
  · linear_combination (-343*a^4+490*a^2+111*a+b^2*(343*a^2+49*a+147)+
      b*(343*a^3+49*a^2+147*a)+270)*hb+(343*a^3-343*a+232)*ha

private noncomputable def expr (a b g : ℂ) (n : Int) : ℂ :=
  (U a*a^n+U b*b^n+U g*g^n)/23

private theorem formula {a b g : ℂ} (ha : a^3=a+1) (hb : b^2+a*b+a^2=1)
    (hg : g = -a-b) (x : Nat) : (P (-(x : Int)) : ℂ) = expr a b g (-(x : Int)) := by
  obtain ⟨hb',hg',_,h0,h1,h2,_⟩ := identities ha hb hg
  have root {y : ℂ} (hy : y^3=y+1) (n : Int) : y^(n+3) = y^(n+1)+y^n := by
    have yn : y ≠ 0 := by rintro rfl; norm_num at hy
    rw [zpow_add₀ yn, zpow_add₀ yn]
    norm_num; rw [hy]; ring
  have stepEq (n : Int) : expr a b g (n+3) = expr a b g (n+1)+expr a b g n := by
    unfold expr; rw [root ha n, root hb' n, root hg' n]; ring
  have triple (k : Nat) : ∀ i : Fin 3, (P (-(k : Int)+(i.val : Int)) : ℂ) =
      expr a b g (-(k : Int)+(i.val : Int)) := by
    induction k with
    | zero =>
      intro i; fin_cases i
      · norm_num [expr, initial.1, h0]
      · norm_num [expr, initial.2.1, h1]
      · norm_num [expr, initial.2.2, h2]
    | succ k ih =>
      intro i; fin_cases i
      · let j := -((k+1 : Nat) : Int)
        have hP := recurrence j
        have hr := stepEq j
        have hA := ih 0
        have hB := ih 2
        change (P (j+0) : ℂ) = expr a b g (j+0)
        rw [add_zero]
        have eA : j+1 = -(k : Int)+(0 : Fin 3).val := by dsimp [j]; omega
        have eB : j+3 = -(k : Int)+(2 : Fin 3).val := by dsimp [j]; omega
        have hC : (P (j+3) : ℂ) = (P (j+1) : ℂ)+(P j : ℂ) := by exact_mod_cast hP
        rw [eA,eB,hA,hB] at hC
        rw [eA,eB] at hr
        linear_combination hC.symm + hr
      · change (P (-((k+1 : Nat):Int)+1) : ℂ) = expr a b g (-((k+1 : Nat):Int)+1)
        rw [show -((k+1 : Nat):Int)+1 = -(k:Int)+0 by omega]
        exact ih 0
      · change (P (-((k+1 : Nat):Int)+2) : ℂ) = expr a b g (-((k+1 : Nat):Int)+2)
        rw [show -((k+1 : Nat):Int)+2 = -(k:Int)+1 by omega]
        exact ih 1
  simpa using triple x 0

private theorem quotient_re {u : ℂ} (hu : u ≠ 0) :
    (u/conj u).re * ‖u‖^2 = 2*u.re^2-‖u‖^2 := by
  have hc : conj u ≠ 0 := by simpa using hu
  have e : (u/conj u)*((‖u‖^2 : ℝ) : ℂ) = u*u := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']; field_simp
  have hr := congrArg Complex.re e
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hr
  have hs := u.sq_norm
  rw [Complex.normSq_apply] at hs
  nlinarith

/-- The analytic data needed by the reduction, derived from the signed recurrence. -/
theorem phase_model {r : ℝ} (h1 : 1 < r) (h3 : r^3=r+1) :
    ∃ (b : ℝ) (z eta : ℂ), 1 ≤ b ∧ 2 ≤ b^6 ∧ ‖z‖=1 ∧ ‖eta‖=1 ∧
      z.re=(r-1)/2 ∧ eta.re=1-23*Phase.c r*(1-Phase.c r)*(1-Phase.c r)/2 ∧
      ∀ x : Nat, b^x*‖z^x-eta‖ ≤ 5*(|(P (-(x : Int)) : ℝ)|+1) := by
  obtain ⟨rl,rh⟩ := Phase.root_ok h1.le h3
  have lo : (13:ℝ)/10 ≤ r := by
    have : (13:ℝ) ≤ 10*(Phase.root.lo : ℝ) := by exact_mod_cast (by decide +kernel : (13:ℚ) ≤ 10*Phase.root.lo)
    linarith
  have hi : r ≤ (4:ℝ)/3 := by
    have : 3*(Phase.root.hi : ℝ) ≤ 4 := by exact_mod_cast (by decide +kernel : 3*Phase.root.hi ≤ 4)
    linarith
  have rc : 0 < Phase.c r ∧ Phase.c r < 1 := by
    unfold Phase.c
    constructor
    · positivity
    · nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ r) hi]
  let b : ℂ := ⟨-r/2, Real.sqrt (3*r^2-4)/2⟩
  let g := conj b
  let u := U b / 23
  have sq := Real.sq_sqrt (show 0 ≤ 3*r^2-4 by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 13/10) lo])
  have ha : (r:ℂ)^3=(r:ℂ)+1 := by exact_mod_cast h3
  have hb : b^2+(r:ℂ)*b+(r:ℂ)^2=1 := by
    apply Complex.ext <;>
      simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im] <;> dsimp [b] <;> nlinarith
  have hg : g = -(r:ℂ)-b := by
    apply Complex.ext <;> simp [b,g]
    ring
  obtain ⟨_,_,prod,h0,_,_,hprod⟩ := identities ha hb hg
  have nb : ‖b‖^2 = r^2-1 := by
    change b*conj b = (r:ℂ)^2-1 at prod
    rw [Complex.mul_conj'] at prod
    exact_mod_cast prod
  have rb : r*‖b‖^2 = 1 := by rw [nb]; nlinarith
  have bn : b ≠ 0 := by rintro h; rw [h] at rb; simp at rb
  have gn : g ≠ 0 := by simpa [g] using bn
  have cu : conj u = U g/23 := by simp [U, u, g, map_ofNat]
  have ca : ((Phase.c r : ℝ) : ℂ) = U (r:ℂ)/23 := by push_cast [Phase.c, U]; ring
  have sm : ((Phase.c r : ℝ) : ℂ)+u+conj u=1 := by rw [ca,cu]; dsimp [u]; linear_combination h0/23
  have su : 2*u.re = 1-Phase.c r := by
    have e := congrArg Complex.re sm
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.conj_re] at e
    linarith
  have pm : (23:ℂ)*((Phase.c r : ℝ):ℂ)*(u*conj u)=1 := by
    rw [ca,cu]; dsimp [u]; linear_combination hprod/529
  rw [Complex.mul_conj'] at pm
  have nu : 23*Phase.c r*‖u‖^2=1 := by exact_mod_cast pm
  have un : u ≠ 0 := by rintro h; rw [h] at nu; simp at nu
  have un' : conj u ≠ 0 := by simpa using un
  let z := b/g
  let eta := -(u/conj u)
  have zr : z.re = (r-1)/2 := by
    apply (mul_left_inj' (pow_ne_zero 2 (norm_ne_zero_iff.mpr bn))).mp
    change (b/conj b).re*‖b‖^2 = _
    rw [quotient_re bn, nb]; dsimp [b]; nlinarith
  have er : eta.re = 1-23*Phase.c r*(1-Phase.c r)*(1-Phase.c r)/2 := by
    have he := quotient_re un
    have he' := congrArg (fun v : ℝ => v*(23*Phase.c r)) he
    change -(u/conj u).re = _
    rw [← su]
    nlinarith [congrArg (fun v : ℝ => v*(u/conj u).re) nu]
  have bp := norm_pos_iff.mpr bn
  have bp' : ‖b‖ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (sq_nonneg ‖b‖)]
  have scale : (‖b‖⁻¹)^2 = r := by field_simp; linarith
  have uc : 1 ≤ 5*‖u‖ := by
    by_contra! h
    have huu : ‖u‖ ≤ 1/5 := by linarith
    nlinarith [mul_self_le_mul_self (norm_nonneg u) huu,
      mul_nonneg (sub_nonneg.mpr rc.2.le) (sq_nonneg ‖u‖)]
  refine ⟨‖b‖⁻¹,z,eta,(one_le_inv₀ bp).mpr bp', ?_, ?_, ?_, zr,er,?_⟩
  · rw [show (6:Nat)=2*3 by decide, pow_mul,scale,h3]; linarith
  · simp [z,g,bn]
  · simp [eta,un]
  · intro x
    have eqn : (conj u*b⁻¹^x)*(z^x-eta) = (P (-(x:Int)):ℂ)-((Phase.c r : ℝ):ℂ)*(r:ℂ)⁻¹^x := by
      rw [formula ha hb hg x, ca]
      simp only [expr, zpow_neg, zpow_natCast, inv_pow, z, eta, div_pow]
      rw [cu]
      dsimp only [u]
      have ug : U g ≠ 0 := by intro h; rw [cu,h,zero_div] at un'; contradiction
      field_simp
      ring
    have hnorm := congrArg norm eqn
    simp only [norm_mul, norm_pow, norm_inv, Complex.norm_conj] at hnorm
    have htri := norm_sub_le ((P (-(x:Int)) : ℤ) : ℂ) (((Phase.c r : ℝ):ℂ)*(r:ℂ)⁻¹^x)
    have rr : |r|⁻¹^x ≤ 1 := pow_le_one₀ (by positivity) (by rw [abs_of_pos (by linarith)]; exact (inv_le_one₀ (by linarith)).mpr h1.le)
    simp only [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast] at htri
    rw [abs_of_pos rc.1] at htri
    have hc := mul_le_mul rc.2.le rr (by positivity) zero_le_one
    rw [← hnorm] at htri
    have ht := mul_le_mul_of_nonneg_right uc (show 0 ≤ ‖b‖⁻¹^x*‖z^x-eta‖ by positivity)
    nlinarith

end Padovan.Binet
