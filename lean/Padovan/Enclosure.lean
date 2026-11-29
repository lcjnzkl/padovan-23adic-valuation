module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Padovan.Enclosure

structure Box where
  lo : ℚ
  hi : ℚ

def Holds (b : Box) (x : ℝ) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)
def point (r : ℚ) : Box := ⟨r, r⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo, a.hi+b.hi⟩
def sub (a b : Box) : Box := ⟨a.lo-b.hi, a.hi-b.lo⟩
def quot (a : Box) (n : Nat) : Box := ⟨a.lo/n, a.hi/n⟩
def grid : ℚ := 2^384
def down (x : ℚ) : ℚ := (⌊x*grid⌋ : ℤ) / grid
def up (x : ℚ) : ℚ := (⌈x*grid⌉ : ℤ) / grid

theorem down_le (x : ℚ) : down x ≤ x :=
  (div_le_iff₀ (show 0 < grid by unfold grid; positivity)).mpr (Int.floor_le _)

theorem le_up (x : ℚ) : x ≤ up x :=
  (le_div_iff₀ (show 0 < grid by unfold grid; positivity)).mpr (Int.le_ceil _)

def mul (a b : Box) : Box :=
  let ll := a.lo*b.lo
  let lh := a.lo*b.hi
  let hl := a.hi*b.lo
  let hh := a.hi*b.hi
  ⟨down (min (min ll lh) (min hl hh)), up (max (max ll lh) (max hl hh))⟩

theorem point_ok (r : ℚ) : Holds (point r) (r : ℝ) := ⟨le_rfl, le_rfl⟩

theorem add_ok {a b x y} (ha : Holds a x) (hb : Holds b y) :
    Holds (add a b) (x+y) := by
  simpa [Holds, add] using And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

theorem sub_ok {a b x y} (ha : Holds a x) (hb : Holds b y) :
    Holds (sub a b) (x-y) := by
  simpa [Holds, sub] using And.intro (sub_le_sub ha.1 hb.2) (sub_le_sub ha.2 hb.1)

theorem quot_ok {a x} (ha : Holds a x) (n : Nat) : Holds (quot a n) (x/n) := by
  simpa [Holds, quot] using And.intro (div_le_div_of_nonneg_right ha.1 (Nat.cast_nonneg n))
    (div_le_div_of_nonneg_right ha.2 (Nat.cast_nonneg n))

private theorem lower_four {l a b c d x y : ℝ} (ax : a ≤ x) (xb : x ≤ b)
    (cy : c ≤ y) (yd : y ≤ d)
    (lac : l ≤ a*c) (lad : l ≤ a*d) (lbc : l ≤ b*c) (lbd : l ≤ b*d) : l ≤ x*y := by
  rcases le_total 0 x with hx | hx
  · apply le_trans _ (mul_le_mul_of_nonneg_left cy hx)
    rcases le_total 0 c with hc | hc
    · exact lac.trans (mul_le_mul_of_nonneg_right ax hc)
    · exact lbc.trans (mul_le_mul_of_nonpos_right xb hc)
  · apply le_trans _ (mul_le_mul_of_nonpos_left yd hx)
    rcases le_total 0 d with hd | hd
    · exact lad.trans (mul_le_mul_of_nonneg_right ax hd)
    · exact lbd.trans (mul_le_mul_of_nonpos_right xb hd)

private theorem upper_four {l a b c d x y : ℝ} (ax : a ≤ x) (xb : x ≤ b)
    (cy : c ≤ y) (yd : y ≤ d)
    (lac : a*c ≤ l) (lad : a*d ≤ l) (lbc : b*c ≤ l) (lbd : b*d ≤ l) : x*y ≤ l := by
  rcases le_total 0 x with hx | hx
  · apply le_trans (mul_le_mul_of_nonneg_left yd hx)
    rcases le_total 0 d with hd | hd
    · exact (mul_le_mul_of_nonneg_right xb hd).trans lbd
    · exact (mul_le_mul_of_nonpos_right ax hd).trans lad
  · apply le_trans (mul_le_mul_of_nonpos_left cy hx)
    rcases le_total 0 c with hc | hc
    · exact (mul_le_mul_of_nonneg_right xb hc).trans lbc
    · exact (mul_le_mul_of_nonpos_right ax hc).trans lac

theorem mul_ok {a b x y} (ha : Holds a x) (hb : Holds b y) :
    Holds (mul a b) (x*y) := by
  have lo : (mul a b).lo ≤ min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)) :=
    down_le _
  have hi : max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi)) ≤ (mul a b).hi :=
    le_up _
  simp only [le_min_iff, max_le_iff] at lo hi
  constructor
  · apply lower_four ha.1 ha.2 hb.1 hb.2 <;>
      first | exact_mod_cast lo.1.1 | exact_mod_cast lo.1.2 |
              exact_mod_cast lo.2.1 | exact_mod_cast lo.2.2
  · apply upper_four ha.1 ha.2 hb.1 hb.2 <;>
      first | exact_mod_cast hi.1.1 | exact_mod_cast hi.1.2 |
              exact_mod_cast hi.2.1 | exact_mod_cast hi.2.2

end Padovan.Enclosure
