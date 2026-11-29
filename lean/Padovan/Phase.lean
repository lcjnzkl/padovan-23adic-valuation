module
public import Padovan.Enclosure

@[expose] public section
namespace Padovan.Phase
open Enclosure

def rootLo : ℚ :=
  52196545159832519699623914072850062075682566290016339256399800396584955229379043766194335819655848158240513753272153 / grid
def root : Box := ⟨rootLo, rootLo + 1/grid⟩
def coeff : Box := quot (add (add (mul (mul (point 7) root) root) root) (point 3)) 23
def rz : Box := quot (sub root (point 1)) 2
def re : Box :=
  let t := sub (point 1) coeff
  sub (point 1) (quot (mul (mul (mul (point 23) coeff) t) t) 2)

noncomputable def c (x : ℝ) := (7*x*x+x+3)/23

private theorem mono_cubic {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) :
    x^3-x ≤ y^3-y := by
  have hp : 0 ≤ y^2+y*x+x^2-1 := by
    nlinarith [sq_nonneg y, mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ x by linarith),
      mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ x+1 by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hp]

theorem root_ok {r : ℝ} (h1 : 1 ≤ r) (h3 : r^3 = r+1) : Holds root r := by
  have facts : 1 ≤ root.lo ∧ 1 ≤ root.hi ∧ root.lo^3-root.lo < 1 ∧ 1 < root.hi^3-root.hi := by
    decide +kernel
  obtain ⟨_, hi, loSign, hiSign⟩ := facts
  have sl : (root.lo : ℝ)^3-root.lo < 1 := by exact_mod_cast loSign
  have sh : 1 < (root.hi : ℝ)^3-root.hi := by exact_mod_cast hiSign
  constructor
  · by_contra! h
    linarith [mono_cubic h1 h.le]
  · by_contra! h
    linarith [mono_cubic (by exact_mod_cast hi) h.le]

theorem inputs_ok {r : ℝ} (hr : Holds root r) :
    Holds rz ((r-1)/2) ∧ Holds re (1-23*c r*(1-c r)*(1-c r)/2) := by
  have hp (n : Nat) : Holds (point n) (n : ℝ) := by simpa using point_ok (n : ℚ)
  have hc : Holds coeff (c r) := by
    simpa [coeff, c] using quot_ok (add_ok (add_ok (mul_ok (mul_ok (hp 7) hr) hr) hr) (hp 3)) 23
  have ht := sub_ok (hp 1) hc
  constructor
  · simpa [rz] using quot_ok (sub_ok hr (hp 1)) 2
  · simpa [re] using sub_ok (hp 1) (quot_ok (mul_ok (mul_ok (mul_ok (hp 23) hc) ht) ht) 2)

def Q : Nat := 24485761152891154231
def bits : List Bool := (List.range 65).reverse.map Q.testBit
def decode (k : Nat) (b : Bool) := 2*k + b.toNat

def next (x : Box) (p : Box × Box) (bit : Bool) : Box × Box :=
  let twice (t : Box) := add t t
  let mid := sub (twice (mul p.1 p.2)) x
  if bit then (mid, sub (twice (mul p.2 p.2)) (point 1))
  else (sub (twice (mul p.1 p.1)) (point 1), mid)

def encl (x : Box) : Box := (bits.foldl (next x) (point 1, x)).1

private theorem square {z : ℂ} (hu : ‖z‖ = 1) : (z*z).re = z.re*z.re + z.re*z.re-1 := by
  have := z.sq_norm
  rw [hu, Complex.normSq_apply] at this
  rw [Complex.mul_re]
  nlinarith

private theorem middle {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    (u*(u*z)).re = u.re*(u*z).re + u.re*(u*z).re-z.re := by
  have h := u.sq_norm
  rw [hu, Complex.normSq_apply] at h
  simp only [Complex.mul_re, Complex.mul_im]
  nlinarith [congrArg (· * z.re) h]

private theorem enclose_next {z : ℂ} (hz : ‖z‖ = 1) {x : Box} (hx : Holds x z.re)
    {p : Box × Box} {k : Nat} (h : Holds p.1 (z^k).re ∧ Holds p.2 (z^(k+1)).re)
    (b : Bool) : Holds (next x p b).1 (z^(decode k b)).re ∧
      Holds (next x p b).2 (z^(decode k b + 1)).re := by
  have unit (i : Nat) : ‖z^i‖ = 1 := by simp [norm_pow, hz]
  have sq (i : Nat) {a : Box} (ha : Holds a (z^i).re) :
      Holds (sub (add (mul a a) (mul a a)) (point 1)) (z^(2*i)).re := by
    rw [two_mul, pow_add, square (unit i)]
    simpa using sub_ok (add_ok (mul_ok ha ha) (mul_ok ha ha)) (point_ok 1)
  have hm : Holds (sub (add (mul p.1 p.2) (mul p.1 p.2)) x) (z^(2*k+1)).re := by
    rw [show 2*k+1 = k+(k+1) by omega, pow_add, pow_succ, middle (unit k)]
    rw [← pow_succ]
    exact sub_ok (add_ok (mul_ok h.1 h.2) (mul_ok h.1 h.2)) hx
  cases b with
  | false => exact ⟨sq k h.1, hm⟩
  | true =>
    exact ⟨hm, (show 2*k+1+1 = 2*(k+1) by omega) ▸ sq (k+1) h.2⟩

theorem encl_ok {z : ℂ} (hz : ‖z‖ = 1) {x : Box} (hx : Holds x z.re) :
    Holds (encl x) (z^Q).re := by
  have fold (bs : List Bool) (k : Nat) (p : Box × Box)
      (h : Holds p.1 (z^k).re ∧ Holds p.2 (z^(k+1)).re) :
      Holds (bs.foldl (next x) p).1 (z^(bs.foldl decode k)).re := by
    induction bs generalizing p k with
    | nil => exact h.1
    | cons b bs ih => exact ih _ _ (enclose_next hz hx h b)
  have hq : bits.foldl decode 0 = Q := by decide +kernel
  rw [← hq]; apply fold
  simpa using And.intro (point_ok 1) hx

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem endpoints : (2^131 : ℚ)*(1-(encl rz).lo) < 1 ∧ (encl re).hi < 0 := by decide +kernel

/-- The paper's phase certificate, for actual complex units (not just two integer checks). -/
theorem certificate {r : ℝ} {z eta : ℂ} (h1 : 1 ≤ r) (h3 : r^3 = r+1)
    (hz : ‖z‖ = 1) (he : ‖eta‖ = 1) (rz' : z.re = (r-1)/2)
    (re' : eta.re = 1-23*c r*(1-c r)*(1-c r)/2) :
    ‖z^Q-1‖ < 1/(2^65 : ℝ) ∧ (eta^Q).re < 0 := by
  obtain ⟨az, ae⟩ := inputs_ok (root_ok h1 h3)
  rw [← rz'] at az; rw [← re'] at ae
  obtain ⟨l, _⟩ := encl_ok hz az
  obtain ⟨_, u⟩ := encl_ok he ae
  have ll : (2^131 : ℝ)*(1-((encl rz).lo : ℝ)) < 1 := by exact_mod_cast endpoints.1
  have uu : ((encl re).hi : ℝ) < 0 := by exact_mod_cast endpoints.2
  refine ⟨?_, u.trans_lt uu⟩
  have hN : ‖z^Q‖ = 1 := by simp [norm_pow, hz]
  have hs := (z^Q).sq_norm
  rw [hN, Complex.normSq_apply] at hs
  have ht := (z^Q-1).sq_norm
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, sub_zero] at ht
  nlinarith [sq_nonneg (‖z^Q-1‖ - 1/(2^65 : ℝ))]

private theorem power_dist {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (k : Nat) :
    ‖u^k-v^k‖ ≤ k*‖u-v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show u^(k+1)-v^(k+1) = (u^k-v^k)*u+v^k*(u-v) by ring]
    calc
      _ ≤ ‖(u^k-v^k)*u‖+‖v^k*(u-v)‖ := norm_add_le _ _
      _ = ‖u^k-v^k‖ + ‖u-v‖ := by simp [norm_pow, hu, hv]
      _ ≤ (k+1 : Nat)*‖u-v‖ := by push_cast; linarith

theorem separation {r : ℝ} {z eta : ℂ} (h1 : 1 ≤ r) (h3 : r^3 = r+1)
    (hz : ‖z‖ = 1) (he : ‖eta‖ = 1) (rz' : z.re = (r-1)/2)
    (re' : eta.re = 1-23*c r*(1-c r)*(1-c r)/2) (x : Nat) (hx : x < 2^62) :
    1 < 2*(Q : ℝ)*‖z^x-eta‖ := by
  obtain ⟨hsmall, hleft⟩ := certificate h1 h3 hz he rz' re'
  have hx' : (x : ℝ) ≤ 2^62 := by exact_mod_cast hx.le
  have h₁ := power_dist (u := z^Q) (v := 1) (by simp [hz]) (by simp) x
  simp only [one_pow] at h₁
  have h₂ := power_dist (u := z^x) (v := eta) (by simp [hz]) he Q
  have ha := Complex.abs_re_le_norm (eta^Q-1)
  simp only [Complex.sub_re, Complex.one_re] at ha
  have hb : 1 ≤ ‖eta^Q-1‖ := by linarith [neg_le_abs ((eta^Q).re-1)]
  have hc := norm_add_le (eta^Q-(z^x)^Q) ((z^x)^Q-1)
  rw [sub_add_sub_cancel, norm_sub_rev (eta^Q) ((z^x)^Q)] at hc
  have hp : (z^x)^Q = (z^Q)^x := by rw [← pow_mul, Nat.mul_comm x Q, pow_mul]
  rw [hp] at hc h₂
  have hd := mul_le_mul hx' hsmall.le (norm_nonneg _) (by positivity : (0:ℝ) ≤ 2^62)
  linarith only [hb, hc, h₁, h₂, hd]

end Padovan.Phase
