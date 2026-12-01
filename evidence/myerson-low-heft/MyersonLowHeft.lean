import Std

/-!
# Myerson's low-heft question

An interval has points 1 through n. A pair (a,m) represents the residue class
x mod m = a. The public target and all of its definitions are included below.
The last two theorems give the exact certified bound and rule out h < 49/50.

Check with Lean 4.33.1 from the directory containing this file:
    lean +leanprover/lean4:v4.33.1 MyersonLowHeft.lean

Codex developed the argument and formalization. Gemini assisted with the
corollary answering the existence question. Prepared for review by gyjdb.
-/

namespace OMA.S_myerson_interval_cover_low_heft

def interval (n : Nat) : List Nat := (List.range n).map Nat.succ

def hit (c : Nat × Nat) (x : Nat) : Bool := x % c.2 == c.1

def valid (n : Nat) (cs : List (Nat × Nat)) : Prop :=
  (cs.map Prod.snd).Nodup ∧
  cs.all (fun c => decide (0 < c.2 ∧ 2 ≤ ((interval n).filter (hit c)).length)) ∧
  (interval n).all (fun x => (cs.filter fun c => hit c x).length == 1)

def heft (cs : List (Nat × Nat)) : Rat := (cs.map fun c => 1 / (c.2 : Rat)).sum

end OMA.S_myerson_interval_cover_low_heft

namespace Myerson.Certificate

def heights : List Int := [
  0, 1600, 3144, 4936, 7209, 9815, 12396, 14977, 16577, 18177, 18586,
  18177, 16577, 14977, 12396, 9815, 7209, 4936, 3144, 1600, 0]

end Myerson.Certificate

/-!
Weighted covering bound for Myerson's lower-heft problem.

The interval weights are normalized so that every allowed residue class of
modulus m collects weight at most 1/m. The theorem then bounds the total
interval weight by the heft of any cover, allowing overlaps.
-/

namespace MyersonWeight

private theorem ratAddMono {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr hab) (Rat.add_le_add_left.mpr hcd)

private theorem sumMono {α : Type} (xs : List α) (f g : α → Rat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    exact ratAddMono (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem sumNonneg {α : Type} (xs : List α) (f : α → Rat)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have hh := ratAddMono (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    simpa only [Rat.zero_add, List.map_cons, List.sum_cons] using hh

private theorem memberLeSum {α : Type} (xs : List α) (f : α → Rat)
    (h : ∀ x ∈ xs, 0 ≤ f x) {a : α} (ha : a ∈ xs) : f a ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have ht := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp ha with rfl | ha
    · have hh := ratAddMono (Rat.le_refl (a := f a)) (sumNonneg xs f ht)
      simpa only [Rat.add_zero, List.map_cons, List.sum_cons] using hh
    · have hh := ratAddMono (h x List.mem_cons_self) (ih ht ha)
      simpa only [Rat.zero_add, List.map_cons, List.sum_cons] using hh

private theorem sumAdd {α : Type} (xs : List α) (f g : α → Rat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [Rat.add_assoc, Rat.add_left_comm]

private theorem sumTranspose {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [Rat.zero_add] using ih
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sumAdd ys (f x) (fun y => (xs.map (fun z => f z y)).sum)).symm

/-- A nonnegative point weight, bounded above on each class by its cost,
gives a lower bound on the cost of every covering family. -/
theorem total_le_cover_cost {Point Class : Type} (points : List Point) (classes : List Class)
    (hit : Class → Point → Bool) (weight : Point → Rat) (cost : Class → Rat)
    (nonneg : ∀ x ∈ points, 0 ≤ weight x)
    (covers : ∀ x ∈ points, ∃ c ∈ classes, hit c x = true)
    (bound : ∀ c ∈ classes,
      (points.map (fun x => if hit c x then weight x else 0)).sum ≤ cost c) :
    (points.map weight).sum ≤ (classes.map cost).sum := by
  let f := fun x c => if hit c x then weight x else (0 : Rat)
  have pointwise (x) (hx : x ∈ points) : weight x ≤ (classes.map (f x)).sum := by
    obtain ⟨c, hc, hhit⟩ := covers x hx
    have hf (k) (_ : k ∈ classes) : 0 ≤ f x k := by
      dsimp [f]
      split <;> first | exact nonneg x hx | exact Rat.le_refl
    have h := memberLeSum classes (f x) hf hc
    simpa only [f, hhit, ite_true] using h
  calc
    (points.map weight).sum ≤ _ := sumMono points _ _ pointwise
    _ = _ := sumTranspose points classes f
    _ ≤ (classes.map cost).sum := sumMono classes _ cost bound

/-- Myerson's rational heft is the sum of the reciprocal moduli. Residues
are stored first and moduli second, as in the Left to Solve entry. -/
theorem heft_of_interval_weights (n : Nat) (classes : List (Nat × Nat)) (weight : Nat → Rat)
    (nonneg : ∀ x ∈ (List.range n).map Nat.succ, 0 ≤ weight x)
    (covers : ∀ x ∈ (List.range n).map Nat.succ,
      ∃ c ∈ classes, (x % c.2 == c.1) = true)
    (bound : ∀ c ∈ classes, (((List.range n).map Nat.succ).map
      (fun x => if x % c.2 == c.1 then weight x else 0)).sum ≤ 1 / (c.2 : Rat)) :
    (((List.range n).map Nat.succ).map weight).sum ≤
      (classes.map (fun c => 1 / (c.2 : Rat))).sum :=
  total_le_cover_cost _ classes (fun c x => x % c.2 == c.1) weight _ nonneg covers bound

/-- A rational certificate for one interval length. Its class bound is
required exactly for positive moduli with at least two hits. -/
structure IntervalCertificate (n : Nat) (lower : Rat) where
  weight : Nat → Rat
  nonneg : ∀ x ∈ (List.range n).map Nat.succ, 0 ≤ weight x
  mass : lower ≤ (((List.range n).map Nat.succ).map weight).sum
  class_bound : ∀ (c : Nat × Nat), 0 < c.2 →
    2 ≤ (((List.range n).map Nat.succ).filter (fun x => x % c.2 == c.1)).length →
    (((List.range n).map Nat.succ).map
      (fun x => if x % c.2 == c.1 then weight x else 0)).sum ≤ 1 / (c.2 : Rat)

/-- The last two conjuncts of the platform's `valid` predicate suffice to
turn an interval certificate into a universal lower bound at that length. -/
theorem heft_of_certificate {n : Nat} {lower : Rat} (cert : IntervalCertificate n lower)
    (classes : List (Nat × Nat))
    (restricted : classes.all (fun c => decide (0 < c.2 ∧ 2 ≤
      (((List.range n).map Nat.succ).filter (fun x => x % c.2 == c.1)).length)) = true)
    (partition : ((List.range n).map Nat.succ).all
      (fun x => (classes.filter (fun c => x % c.2 == c.1)).length == 1) = true) :
    lower ≤ (classes.map (fun c => 1 / (c.2 : Rat))).sum := by
  apply Rat.le_trans cert.mass
  apply heft_of_interval_weights n classes cert.weight cert.nonneg
  · intro x hx
    have hone := eq_of_beq (List.all_eq_true.mp partition x hx)
    have hpos : 0 < (classes.filter (fun c => x % c.2 == c.1)).length := by
      rw [hone]
      decide
    obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos hpos
    exact ⟨c, List.mem_filter.mp hc⟩
  · intro c hc
    obtain ⟨hm, ht⟩ := of_decide_eq_true (List.all_eq_true.mp restricted c hc)
    exact cert.class_bound c hm ht

end MyersonWeight

/-! Refinement of a residue class into two classes of twice its modulus.
This reduces every positive modulus with at least two hits to moduli
larger than a quarter of the interval length. -/

namespace MyersonSplit

def points (n : Nat) : List Nat := (List.range n).map Nat.succ

def hits (n a m : Nat) : List Nat := (points n).filter (fun x => x % m == a)

def TwoHits (n a m : Nat) : Prop := 2 ≤ (hits n a m).length

def mass (n : Nat) (weight : Nat → Int) (a m : Nat) : Int :=
  ((points n).map (fun x => if x % m == a then weight x else 0)).sum

theorem mem_points {n x : Nat} : x ∈ points n ↔ 0 < x ∧ x ≤ n := by
  cases x with
  | zero => simp [points]
  | succ x => simp [points]; omega

theorem mem_hits {n x a m : Nat} : x ∈ hits n a m ↔ 0 < x ∧ x ≤ n ∧ x % m = a := by
  simp [hits, mem_points, and_assoc]

private theorem length_of_distinct {xs : List Nat} {x y : Nat}
    (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) : 2 ≤ xs.length := by
  cases xs with
  | nil => simp at hx
  | cons z zs =>
    cases zs with
    | nil => simp_all
    | cons => simp

theorem two_hits_of_small {n a m : Nat}
    (hm : 0 < m) (ha : a < m) (hsmall : 2*m ≤ n) : TwoHits n a m := by
  by_cases hz : a = 0
  · subst a
    apply length_of_distinct (x := m) (y := m+m)
    · exact mem_hits.mpr ⟨hm, by omega, Nat.mod_self _⟩
    · exact mem_hits.mpr ⟨by omega, by omega, by simp⟩
    · omega
  · apply length_of_distinct (x := a) (y := a+m)
    · exact mem_hits.mpr ⟨by omega, by omega, Nat.mod_eq_of_lt ha⟩
    · exact mem_hits.mpr ⟨by omega, by omega, by simp [Nat.mod_eq_of_lt ha]⟩
    · omega

private theorem mod_double (x m : Nat) (hm : 0 < m) :
    x % (2*m) = x % m ∨ x % (2*m) = x % m + m := by
  have hmod := Nat.mod_mod_of_dvd x (show m ∣ 2*m from Nat.dvd_mul_left ..)
  have hr := Nat.mod_lt x (show 0 < 2*m by omega)
  by_cases h : x % (2*m) < m
  · left
    rwa [Nat.mod_eq_of_lt h] at hmod
  · right
    rw [Nat.mod_eq_sub_mod (by omega : m ≤ x % (2*m)),
      Nat.mod_eq_of_lt (by omega : x % (2*m) - m < m)] at hmod
    omega

private theorem split_point (x a m : Nat) (w : Int) (hm : 0 < m) (ha : a < m) :
    (if x % m == a then w else 0) =
      (if x % (2*m) == a then w else 0) +
      (if x % (2*m) == a+m then w else 0) := by
  have hr := Nat.mod_lt x hm
  rcases mod_double x m hm with h | h
  all_goals simp only [beq_iff_eq, h]
  all_goals (repeat' split) <;> omega

theorem split_mass (n : Nat) (weight : Nat → Int) (a m : Nat)
    (hm : 0 < m) (ha : a < m) :
    mass n weight a m = mass n weight a (2*m) + mass n weight (a+m) (2*m) := by
  unfold mass
  induction points n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, split_point x a m (weight x) hm ha]
    omega

/-- Uniform class bound for every eligible modulus from the large-modulus
case. The scaled integer budget is independent of residue and modulus. -/
theorem all_of_large_scaled (n : Nat) (weight : Nat → Int) (scale budget : Int)
    (large : ∀ a m, 0 < m → a < m → n < 4*m → TwoHits n a m →
      scale * ((m : Int) * mass n weight a m) ≤ budget)
    (a m : Nat) (hm : 0 < m) (ht : TwoHits n a m) :
    scale * ((m : Int) * mass n weight a m) ≤ budget := by
  have ha : a < m := by
    have hpos : 0 < (hits n a m).length := by unfold TwoHits at ht; omega
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hpos
    rw [← (mem_hits.mp hx).2.2]
    exact Nat.mod_lt _ hm
  by_cases hbig : n < 4*m
  · exact large a m hm ha hbig ht
  · have hsub (b : Nat) (hb : b < 2*m) :=
      all_of_large_scaled n weight scale budget large b (2*m) (by omega)
        (two_hits_of_small (by omega) hb (by omega))
    have h₀ := hsub a (by omega)
    have h₁ := hsub (a+m) (by omega)
    rw [split_mass n weight a m hm ha, Int.mul_add, Int.mul_add]
    simp only [Int.natCast_mul, Int.mul_assoc] at h₀ h₁
    rw [Int.mul_left_comm scale ((2 : Nat) : Int)] at h₀ h₁
    omega
termination_by n - m
decreasing_by omega

theorem all_of_large (n : Nat) (weight : Nat → Int) (budget : Int)
    (large : ∀ a m, 0 < m → a < m → n < 4*m → TwoHits n a m →
      (m : Int) * mass n weight a m ≤ budget)
    (a m : Nat) (hm : 0 < m) (ht : TwoHits n a m) :
    (m : Int) * mass n weight a m ≤ budget := by
  simpa using all_of_large_scaled n weight 1 budget (by simpa using large) a m hm ht

end MyersonSplit

/-! A residue class with modulus bigger than a quarter of the interval length
is supported on its first four positive representatives. -/
namespace Myerson.Class

def first (a m : Nat) : Nat := if a = 0 then m else a

theorem first_pos {a m : Nat} (hm : 0 < m) : 0 < first a m := by
  unfold first
  split <;> omega

theorem four_hits {x a m : Nat} (hm : 0 < m) (hx : 0 < x) (hl : x < 4*m)
    (hit : x % m = a) : x = first a m ∨ x = first a m + m ∨
      x = first a m + 2*m ∨ x = first a m + 3*m := by
  have hq := (Nat.div_lt_iff_lt_mul hm).2 hl
  have hex := Nat.mod_add_div x m
  rw [hit] at hex
  have qcases (k : Nat) (hk : k < 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have casesq := qcases _ hq
  unfold first
  rcases casesq with h | h | h | h <;> rw [h] at hex <;> split <;> omega

private theorem range_single (n p : Nat) (v : Int) :
    ((List.range n).map (fun i => if i+1 = p then v else 0)).sum =
      if 0 < p ∧ p ≤ n then v else 0 := by
  induction n with
  | zero => rw [if_neg (by omega : ¬ (0 < p ∧ p ≤ 0))]; rfl
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.sum_append_int, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, ih]
    split <;> split <;> split <;> first | omega | simp_all

private theorem mapSumMono (l : List Nat) (f g : Nat → Int)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a t ih =>
    exact Int.add_le_add (h a List.mem_cons_self)
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem mapSumAdd (l : List Nat) (f g : Nat → Int) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- The four evaluation points can extend past the interval when their weights are nonnegative. -/
theorem mass_le_four (n a m : Nat) (w : Nat → Int) (hn : n < 4*m) (hm : 0 < m)
    (hw : ∀ x, 0 ≤ w x) :
    (((List.range n).map Nat.succ).map (fun x => if x % m == a then w x else 0)).sum ≤
      w (first a m) + w (first a m + m) + w (first a m + 2*m) + w (first a m + 3*m) := by
  let b := first a m
  let term := fun (p i : Nat) => if i+1 = p then w p else 0
  have ht (p i : Nat) : 0 ≤ term p i := by dsimp [term]; split <;> grind
  have hp : ∀ i ∈ List.range n,
      (if (i+1) % m == a then w (i+1) else 0) ≤
      term b i + term (b+m) i + term (b+2*m) i + term (b+3*m) i := by
    intro i hi
    have hin := List.mem_range.mp hi
    have h₀ := ht b i
    have h₁ := ht (b+m) i
    have h₂ := ht (b+2*m) i
    have h₃ := ht (b+3*m) i
    split
    next h =>
      have alternatives : i+1 = b ∨ i+1 = b+m ∨ i+1 = b+2*m ∨ i+1 = b+3*m :=
        four_hits hm (Nat.zero_lt_succ i) (by omega) (eq_of_beq h)
      have e : ∀ p, i+1 = p → term p i = w (i+1) := by intro p hp; subst p; simp [term]
      rcases alternatives with h | h | h | h <;> have he := e _ h <;> omega
    next => omega
  simp only [List.map_map, Function.comp_def]
  apply Int.le_trans (mapSumMono _ _ _ hp)
  simp only [mapSumAdd]
  have hsum (p : Nat) : ((List.range n).map (term p)).sum ≤ w p := by
    rw [show (term p) = (fun i => if i+1 = p then w p else 0) from rfl, range_single]
    split <;> grind
  exact Int.add_le_add (Int.add_le_add (Int.add_le_add (hsum _) (hsum _)) (hsum _)) (hsum _)

private theorem unique_length {xs : List Nat} {p : Nat} (nd : xs.Nodup) (h : ∀ x ∈ xs, x = p) :
    xs.length ≤ 1 := by
  cases xs with
  | nil => decide
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b ys =>
      have ha := h a (by simp)
      have hb := h b (by simp)
      simp_all

theorem second_le (n a m : Nat) (hn : n < 4*m) (hm : 0 < m)
    (hh : 2 ≤ (((List.range n).map Nat.succ).filter (fun x => x % m == a)).length) :
    first a m + m ≤ n := by
  apply Classical.byContradiction
  intro h
  let hits := ((List.range n).map Nat.succ).filter (fun x => x % m == a)
  have nd : hits.Nodup := by
    apply List.Pairwise.filter
    apply List.Pairwise.map (R := fun (a b : Nat) => a ≠ b)
    · intro x y hxy hsucc; exact hxy (Nat.succ.inj hsucc)
    · exact List.nodup_range
  have hu : ∀ x ∈ hits, x = first a m := by
    intro x hx
    obtain ⟨hmem, hres⟩ := List.mem_filter.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
    have hlt := List.mem_range.mp hi
    have hrs := four_hits hm (Nat.zero_lt_succ i) (by omega) (eq_of_beq hres)
    omega
  have hu' := unique_length nd hu
  change 2 ≤ hits.length at hh
  omega

end Myerson.Class

/-!
Exact midpoint quadrature for the twenty linear segments of the Myerson weight.
Each integer point represents twenty fine subintervals. For each fixed phase
their midpoints form the translated lattice used in the progression estimate.
-/

namespace Myerson.Mass

open Myerson.Certificate (heights)

def isum (n : Nat) (f : Nat → Int) : Int := ((List.range n).map f).sum

private theorem isum_succ (n : Nat) (f : Nat → Int) :
    isum (n + 1) f = isum n f + f n := by
  simp [isum, List.range_succ]

private theorem isum_add (a b : Nat) (f : Nat → Int) :
    isum (a+b) f = isum a f + isum b (fun j => f (a+j)) := by
  simp [isum, List.range_add, List.map_map, Function.comp_def]

private theorem isum_congr {f g : Nat → Int} (n : Nat) (h : ∀ j < n, f j = g j) :
    isum n f = isum n g := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    rw [isum_succ, isum_succ, ih (fun j hj => h j (by omega)), h n (by omega)]

private theorem isum_blocks (k n : Nat) (f : Nat → Int) :
    isum (k*n) f = isum k (fun i => isum n (fun j => f (i*n+j))) := by
  induction k with
  | zero => simp [isum]
  | succ k ih => rw [Nat.succ_mul, isum_add, isum_succ, ih]

def height (i : Nat) : Int := heights[i]?.getD 0

/-- Integer numerator of the weight at the midpoint of fine cell j on the
20*n mesh. Divide by 2*n to obtain the interpolated height. -/
def midpoint (n j : Nat) : Int :=
  let k : Int := (j % n : Nat)
  (2*(n : Int) - (2*k+1)) * height (j/n) + (2*k+1) * height (j/n+1)

private theorem linear_prefix (n t : Nat) (a b : Int) :
    isum t (fun j => (2*(n : Int) - (2*(j : Int)+1))*a + (2*(j : Int)+1)*b) =
      (t : Int)*(2*(n : Int)-(t : Int))*a + (t : Int)*(t : Int)*b := by
  induction t with
  | zero => simp [isum]
  | succ t ih => rw [isum_succ, ih]; push_cast; grind

theorem midpoint_segment (n i : Nat) (hn : 0 < n) :
    isum n (fun j => midpoint n (i*n+j)) = (n : Int)*(n : Int)*(height i + height (i+1)) := by
  calc
    _ = isum n (fun j => (2*(n:Int)-(2*(j:Int)+1))*height i + (2*(j:Int)+1)*height (i+1)) := by
      apply isum_congr; intro j hj
      have hd : (i*n+j)/n = i := by
        rw [Nat.mul_comm i n, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
      have hm : (i*n+j)%n = j := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
      simp only [midpoint, hd, hm]
    _ = _ := by rw [linear_prefix]; grind

/-- Unnormalized point weight at zero-based index s. -/
def pointWeight (n s : Nat) : Int := isum 20 (fun r => midpoint n (s*20+r))

theorem midpoint_nonneg (n j : Nat) (hn : 0 < n) : 0 ≤ midpoint n j := by
  have heights_nonneg (i : Nat) : 0 ≤ height i := by
    unfold height
    cases hi : heights[i]? with
    | none => decide
    | some v =>
      have hall : heights.all (fun x => decide (0 ≤ x)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall v (List.mem_of_getElem? hi))
  have hm := Nat.mod_lt j hn
  have hleft : 0 ≤ 2*(n:Int) - (2*((j % n : Nat) : Int)+1) := by omega
  have hright : 0 ≤ 2*((j % n : Nat) : Int)+1 := by omega
  exact Int.add_nonneg (Int.mul_nonneg hleft (heights_nonneg _))
    (Int.mul_nonneg hright (heights_nonneg _))

theorem pointWeight_nonneg (n s : Nat) (hn : 0 < n) : 0 ≤ pointWeight n s := by
  have aux (k : Nat) : 0 ≤ isum k (fun r => midpoint n (s*20+r)) := by
    induction k with
    | zero => simp [isum]
    | succ k ih => rw [isum_succ]; exact Int.add_nonneg ih (midpoint_nonneg _ _ hn)
  exact aux 20

/-- Exact mass for all interval lengths. The integer 392496 equals forty
times the area of the piecewise-linear function. -/
theorem total_mass (n : Nat) (hn : 0 < n) :
    isum n (pointWeight n) = (n : Int)*(n : Int)*392496 := by
  change isum n (fun s => isum 20 (fun r => midpoint n (s*20+r))) = _
  rw [← isum_blocks, Nat.mul_comm n 20, isum_blocks]
  have hblocks : isum 20 (fun i => isum n (fun j => midpoint n (i*n+j))) =
      isum 20 (fun i => (n : Int)*(n : Int)*(height i + height (i+1))) :=
    isum_congr _ (fun i _ => midpoint_segment n i hn)
  rw [hblocks]
  have pull (k : Nat) : isum k (fun i => (n : Int)*(n : Int)*(height i + height (i+1))) =
      (n : Int)*(n : Int)*isum k (fun i => height i + height (i+1)) := by
    induction k with
    | zero => simp [isum]
    | succ k ih => rw [isum_succ, isum_succ, ih]; grind
  rw [pull]
  have data : isum 20 (fun i => height i + height (i+1)) = 392496 := by decide +kernel
  rw [data]

end Myerson.Mass

/-! Transfer of a scaled integer bound on every residue class to a rational
bound on the heft of an interval cover. -/

namespace Myerson.Heft

open MyersonSplit (mass points TwoHits)
open Myerson.Mass (isum pointWeight)

/-- The interval, hit test, validity test, and heft used in the original
Left to Solve statement, written with core Lean types. -/
def valid (n : Nat) (cs : List (Nat × Nat)) : Prop :=
  (cs.map Prod.snd).Nodup ∧
  cs.all (fun c => decide (0 < c.2 ∧ 2 ≤ ((points n).filter (fun x => x % c.2 == c.1)).length)) ∧
  (points n).all (fun x => (cs.filter fun c => x % c.2 == c.1).length == 1)

def heft (cs : List (Nat × Nat)) : Rat := (cs.map fun c => 1/(c.2 : Rat)).sum

private theorem sum_normalized (xs : List Nat) (f : Nat → Int) (scale : Rat) {budget : Rat}
    (hb : 0 < budget) :
    (xs.map (fun x => scale * (f x : Rat) / budget)).sum * budget =
      scale * (((xs.map f).sum : Int) : Rat) := by
  induction xs with
  | nil => simp [Rat.zero_mul, Rat.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Rat.intCast_add, Rat.add_mul, Rat.mul_add,
      Rat.div_mul_cancel (Rat.ne_of_gt hb), ih]

private def point (n x : Nat) := pointWeight n (x-1)
private def budget (n : Nat) (numerator : Int) : Int := 40 * (n : Int) * (n : Int) * numerator

private theorem int_total (n : Nat) (hn : 0 < n) :
    ((points n).map (point n)).sum = (n : Int)*(n : Int)*392496 := by
  simpa [points, point, List.map_map, Function.comp_def, isum] using Myerson.Mass.total_mass n hn

private def certificate (n : Nat) (hn : 0 < n) (scale numerator : Int) (lower : Rat)
    (hs : 0 ≤ scale) (hp : 0 < numerator) (ratio : lower * 40 * numerator = (scale : Rat) * 392496)
    (classes : ∀ a m, 0 < m → TwoHits n a m →
      scale * ((m : Int) * mass n (point n) a m) ≤ budget n numerator) :
    MyersonWeight.IntervalCertificate n lower := by
  have hz : (0 : Int) < n := by omega
  have hbz : 0 < budget n numerator :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide : (0 : Int) < 40) hz) hz) hp
  have hb := Rat.intCast_pos.mpr hbz
  let normalized := fun x => (scale : Rat) * (point n x : Rat) / (budget n numerator : Rat)
  refine ⟨normalized, ?_, ?_, ?_⟩
  · intro x _
    apply Rat.le_of_mul_le_mul_right (c := (budget n numerator : Rat)) _ hb
    rw [Rat.zero_mul, Rat.div_mul_cancel (Rat.ne_of_gt hb)]
    exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr hs)
      (Rat.intCast_nonneg.mpr (Myerson.Mass.pointWeight_nonneg _ _ hn))
  · change lower ≤ ((points n).map normalized).sum
    apply Rat.le_of_mul_le_mul_right (c := (budget n numerator : Rat)) _ hb
    rw [show ((points n).map normalized).sum * (budget n numerator : Rat) = _ from
      sum_normalized (points n) (point n) (scale : Rat) hb, int_total n hn]
    simp only [budget, Rat.intCast_mul, Rat.intCast_natCast, Rat.intCast_ofNat]
    have identity := congrArg (fun t : Rat => t*(n : Rat)*(n : Rat)) ratio
    grind
  · intro c hm ht
    change ((points n).map (fun x =>
      if x % c.2 == c.1 then normalized x else 0)).sum ≤ 1 / (c.2 : Rat)
    have hc := classes c.1 c.2 hm ht
    have ratBound := Rat.intCast_le_intCast.mpr hc
    simp only [Rat.intCast_mul, Rat.intCast_natCast] at ratBound
    let f := fun x => if x % c.2 == c.1 then point n x else (0 : Int)
    have view : (fun x => if x % c.2 == c.1 then normalized x else 0) =
        fun x => (scale : Rat) * (f x : Rat) / (budget n numerator : Rat) := by
      funext x
      dsimp [normalized, f]
      split <;> simp [Rat.div_def, Rat.zero_mul, Rat.mul_zero]
    have hm' := Rat.natCast_pos.mpr hm
    rw [view]
    apply Rat.le_of_mul_le_mul_right (c := (c.2 : Rat)) _ hm'
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hm')]
    apply Rat.le_of_mul_le_mul_right (c := (budget n numerator : Rat)) _ hb
    rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_comm (c.2 : Rat) (budget n numerator : Rat),
      ← Rat.mul_assoc, sum_normalized _ f (scale : Rat) hb, Rat.mul_assoc,
      Rat.mul_comm (((_ : Int) : Rat)) (c.2 : Rat)]
    exact ratBound

/-- The exact rounded-grid lower bound, for any length and any valid cover,
given the class inequality for the twenty-phase weights. -/
theorem exact_of_class_bounds (n : Nat) (cs : List (Nat × Nat)) (hn : 0 < n)
    (classes : ∀ a m, 0 < m → TwoHits n a m →
      (m : Int)*mass n (fun x => pointWeight n (x-1)) a m ≤ 40*(n:Int)*(n:Int)*10010)
    (hv : valid n cs) : (392496 / 400400 : Rat) ≤ heft cs :=
  MyersonWeight.heft_of_certificate (certificate n hn 1 10010 _ (by decide) (by decide)
    (by decide +kernel) (by simp only [Int.one_mul]; exact classes)) cs hv.2.1 hv.2.2

/-- The exact lower bound using the rational maximum of the lattice weight. -/
theorem sharp_of_class_bounds (n : Nat) (cs : List (Nat × Nat)) (hn : 0 < n)
    (classes : ∀ a m, 0 < m → TwoHits n a m →
      181840*((m : Int)*mass n (fun x => pointWeight n (x-1)) a m) ≤
        40*(n:Int)*(n:Int)*1818425449)
    (hv : valid n cs) : (1784286816 / 1818425449 : Rat) ≤ heft cs :=
  MyersonWeight.heft_of_certificate (certificate n hn 181840 1818425449 _
    (by decide) (by decide) (by decide +kernel) classes) cs hv.2.1 hv.2.2

theorem of_class_bounds (n : Nat) (cs : List (Nat × Nat)) (hn : 0 < n)
    (classes : ∀ a m, 0 < m → TwoHits n a m →
      (m : Int)*mass n (fun x => pointWeight n (x-1)) a m ≤ 40*(n:Int)*(n:Int)*10010)
    (hv : valid n cs) : (49 / 50 : Rat) ≤ heft cs :=
  Rat.le_trans (by decide +kernel) (exact_of_class_bounds n cs hn classes hv)

end Myerson.Heft

/-!
The numerator `value D X` interpolates the Myerson heights at X/D in knot
coordinates. The grid verification uses rational rectangles with denominator G.
All inequalities are division-free after selecting a segment.
-/

namespace Myerson.Grid

open Myerson.Mass

def G : Int := 2048
def M : Int := 10010

def slope (k : Nat) : Int := height (k+1) - height k
def intercept (k : Nat) : Int := height k - (k:Int)*slope k

def seg (D X : Int) : Nat := min 20 (X / D).toNat

def value (D X : Int) : Int :=
  let k := seg D X
  slope k * X + intercept k * D

private theorem seg_spec {D X : Int} (hd : 0 < D) (hx : 0 ≤ X) :
    let k := seg D X
    k < 21 ∧ (k:Int)*D ≤ X ∧ (k = 20 ∨ X ≤ ((k:Int)+1)*D) := by
  have hp := Int.ediv_nonneg hx (by omega : 0 ≤ D)
  have h₁ := Int.ediv_mul_le X (by omega : D ≠ 0)
  have h₂ := Int.emod_lt_of_pos X hd
  have h₃ := Int.emod_add_ediv_mul X D
  dsimp [seg]
  have hcast : (((X/D).toNat : Nat) : Int) = X/D := Int.toNat_of_nonneg hp
  by_cases h : (X/D).toNat ≤ 20
  · rw [Nat.min_eq_right h]
    refine ⟨by omega, by simpa only [hcast] using h₁, Or.inr ?_⟩
    rw [hcast, Int.add_mul, Int.one_mul]; omega
  · rw [Nat.min_eq_left (by omega : 20 ≤ (X/D).toNat)]
    have hh : (20:Int) ≤ X/D := by omega
    exact ⟨by decide, Int.le_trans (Int.mul_le_mul_of_nonneg_right hh (by omega)) h₁, Or.inl rfl⟩

/-- Largest residual of a spline piece above the proposed line of slope m
on its intersection with the grid interval [l,r]. Piece 20 is the zero tail. -/
def pieceCap (m l r : Int) (k : Nat) : Int :=
  let lo := max l ((k:Int)*G)
  let hi := if k = 20 then r else min r (((k:Int)+1)*G)
  if hi < lo then -1000000000 else
    let delta := slope k - m
    max (delta*lo) (delta*hi) + intercept k * G

def supremum (f : Nat → Int) : Nat → Int
  | 0 => -1000000000
  | n+1 => max (f n) (supremum f n)

private theorem supremum_ge (f : Nat → Int) (n k : Nat) (h : k < n) :
    f k ≤ supremum f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases heq : k = n
    · subst k; exact Int.le_max_left _ _
    · exact Int.le_trans (ih (by omega)) (Int.le_max_right _ _)

/-- Affine upper envelope of the spline on a grid interval. -/
def lineWith (m l r : Int) : Int × Int := (m, supremum (pieceCap m l r) 21)

def line (l r : Int) : Int × Int :=
  let m := slope (seg (2*G) (l+r))
  lineWith m l r

private theorem max_mul_right (a b z : Int) (hz : 0 ≤ z) :
    max a b * z = max (a*z) (b*z) := by
  by_cases h : a ≤ b
  · rw [Int.max_eq_right h, Int.max_eq_right (Int.mul_le_mul_of_nonneg_right h hz)]
  · have h' : b ≤ a := by omega
    rw [Int.max_eq_left h', Int.max_eq_left (Int.mul_le_mul_of_nonneg_right h' hz)]

theorem line_upper_slope (m l r D X : Int) (hd : 0 < D) (hx : 0 ≤ X)
    (hl : l*D ≤ G*X) (hr : G*X ≤ r*D) :
    G*value D X ≤ (lineWith m l r).1*(G*X) + (lineWith m l r).2*D := by
  let k := seg D X
  obtain ⟨hk, hk₁, hk₂⟩ := seg_spec hd hx
  change k < 21 at hk
  change (k:Int)*D ≤ X at hk₁
  change k = 20 ∨ X ≤ ((k:Int)+1)*D at hk₂
  let lo := max l ((k:Int)*G)
  let hi := if k = 20 then r else min r (((k:Int)+1)*G)
  have hG : 0 ≤ G := by decide
  have hLo : lo*D ≤ G*X := by
    dsimp [lo]; rw [max_mul_right _ _ D (by omega)]
    apply Int.max_le.mpr; refine ⟨hl, ?_⟩
    have h := Int.mul_le_mul_of_nonneg_left hk₁ hG
    grind only
  have hHi : G*X ≤ hi*D := by
    dsimp [hi]; split
    · exact hr
    · have h := Int.mul_le_mul_of_nonneg_left (hk₂.resolve_left ‹_›) hG
      rcases Int.le_total r (((k:Int)+1)*G) with ha | ha
      · rw [Int.min_eq_left ha]; exact hr
      · rw [Int.min_eq_right ha]; grind only
  have hlh : ¬ hi < lo := by
    intro h
    have := Int.mul_lt_mul_of_pos_right h hd
    omega
  have hc := supremum_ge (pieceCap m l r) 21 k hk
  have hpd := Int.mul_le_mul_of_nonneg_right hc (Int.le_of_lt hd)
  change (if hi < lo then _ else _) * D ≤ _ at hpd
  rw [if_neg hlh, Int.add_mul, max_mul_right _ _ _ (Int.le_of_lt hd)] at hpd
  have hdelta : (slope k-m)*(G*X) ≤ max (((slope k-m)*lo)*D) (((slope k-m)*hi)*D) := by
    by_cases h : 0 ≤ slope k-m
    · have hh := Int.mul_le_mul_of_nonneg_left hHi h
      apply Int.le_trans _ (Int.le_max_right _ _); grind only
    · have hh := Int.mul_le_mul_of_nonpos_left (by omega : slope k-m ≤ 0) hLo
      apply Int.le_trans _ (Int.le_max_left _ _); grind only
  change G*(slope k*X+intercept k*D) ≤ m*(G*X) + supremum (pieceCap m l r) 21*D
  grind only

theorem line_upper (l r D X : Int) (hd : 0 < D) (hx : 0 ≤ X)
    (hl : l*D ≤ G*X) (hr : G*X ≤ r*D) :
    G*value D X ≤ (line l r).1*(G*X) + (line l r).2*D :=
  line_upper_slope _ _ _ _ _ hd hx hl hr

end Myerson.Grid

/-!
An all-phase lattice bound for normalized spacings of at least one quarter.
A rectangle supplies an affine upper bound for every spline summand. Multiplying
their sum by the spacing gives a quadratic with three Bernstein coefficients.
The recursive check either bounds a rectangle or divides it into four closed
rectangles. The correctness theorems apply to every integer denominator.
-/

namespace Myerson.Grid

def coeff (a s w : Int) : Int × Int :=
  let L₀ := line a (a+w)
  let L₁ := line (a+s) (a+w+(s+w))
  let L₂ := line (a+2*s) (a+w+2*(s+w))
  let L₃ := line (a+3*s) (a+w+3*(s+w))
  let u := L₀.1+L₁.1+L₂.1+L₃.1
  let p := L₁.1+2*L₂.1+3*L₃.1
  let b := L₀.2+L₁.2+L₂.2+L₃.2 + max (u*a) (u*(a+w))
  (p,b)

private theorem linear_cap (u v a w D : Int) (hd : 0 ≤ D) (hl : a*D ≤ v)
    (hr : v ≤ (a+w)*D) : u*v ≤ max (u*a) (u*(a+w)) * D := by
  by_cases hu : 0 ≤ u
  · have hm := Int.mul_le_mul_of_nonneg_left hr hu
    have hm' := Int.mul_le_mul_of_nonneg_right (Int.le_max_right (u*a) (u*(a+w))) hd
    grind only
  · have hm := Int.mul_le_mul_of_nonpos_left (by omega : u ≤ 0) hl
    have hm' := Int.mul_le_mul_of_nonneg_right (Int.le_max_left (u*a) (u*(a+w))) hd
    grind only

abbrev four (D A S : Int) :=
  value D A + value D (A+S) + value D (A+2*S) + value D (A+3*S)

theorem coeff_upper (a s w D A S : Int) (hd : 0 < D)
    (ha : 0 ≤ A) (hs : 0 ≤ S)
    (hal : a*D ≤ G*A) (har : G*A ≤ (a+w)*D)
    (hsl : s*D ≤ G*S) (hsr : G*S ≤ (s+w)*D) :
    G * four D A S ≤ (coeff a s w).1*(G*S) + (coeff a s w).2*D := by
  have h₀ := line_upper a (a+w) D A hd ha hal har
  have h₁ := line_upper (a+s) (a+w+(s+w)) D (A+S) hd (by omega) (by grind only) (by grind only)
  have h₂ := line_upper (a+2*s) (a+w+2*(s+w)) D (A+2*S) hd (by omega) (by grind only) (by grind only)
  have h₃ := line_upper (a+3*s) (a+w+3*(s+w)) D (A+3*S) hd (by omega) (by grind only) (by grind only)
  have hc := linear_cap ((line a (a+w)).1+(line (a+s) (a+w+(s+w))).1+
      (line (a+2*s) (a+w+2*(s+w))).1+(line (a+3*s) (a+w+3*(s+w))).1)
      (G*A) a w D (by omega) hal har
  delta coeff four
  dsimp only
  grind only

def cap : Int := 20*M*G*G

def bernsteinAt (B l r p b : Int) : Bool :=
  decide (l*(p*l+b) ≤ B) && decide (r*(p*r+b) ≤ B) &&
  decide (2*p*l*r + b*(l+r) ≤ 2*B)

theorem quadratic_bound_at (B l r p b D T : Int) (_hd : 0 < D) (hw : l < r)
    (hl : l*D ≤ T) (hr : T ≤ r*D) (hc : bernsteinAt B l r p b = true) :
    T*(p*T+b*D) ≤ B*D*D := by
  simp only [bernsteinAt, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨bl,br⟩,bm⟩ := hc
  let x := r*D-T
  let y := T-l*D
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hy : 0 ≤ y := by dsimp [y]; omega
  have h₁ := Int.mul_nonneg (Int.mul_nonneg hx hx) (Int.sub_nonneg.mpr bl)
  have h₂ := Int.mul_nonneg (Int.mul_nonneg hy hy) (Int.sub_nonneg.mpr br)
  have h₃ := Int.mul_nonneg (Int.mul_nonneg hx hy) (Int.sub_nonneg.mpr bm)
  have hi : (r-l)*(r-l)*(B*D*D - T*(p*T+b*D)) =
      x*x*(B-l*(p*l+b)) + y*y*(B-r*(p*r+b)) +
      x*y*(2*B-(2*p*l*r+b*(l+r))) := by dsimp [x,y]; grind only
  have hres : 0 ≤ (r-l)*(r-l)*(B*D*D - T*(p*T+b*D)) := by omega
  apply Classical.byContradiction; intro hnot
  have hw' : 0 < r-l := by omega
  have hb := Int.mul_neg_of_pos_of_neg (Int.mul_pos hw' hw') (show B*D*D-T*(p*T+b*D)<0 by omega)
  omega

def leafOK (a s w : Int) : Bool :=
  let pb := coeff a s w
  bernsteinAt cap s (s+w) pb.1 pb.2

private theorem leaf_sound (a s w D A S : Int) (hd : 0 < D) (ha : 0 ≤ A) (hs : 0 ≤ S)
    (hw : 0 < w) (hal : a*D ≤ G*A) (har : G*A ≤ (a+w)*D)
    (hsl : s*D ≤ G*S) (hsr : G*S ≤ (s+w)*D) (hc : leafOK a s w = true) :
    S * four D A S ≤ 20*M*D*D := by
  have he := coeff_upper a s w D A S hd ha hs hal har hsl hsr
  have hg : 0 < G := by decide
  have hgs := Int.mul_nonneg (Int.le_of_lt hg) hs
  have hh := Int.mul_le_mul_of_nonneg_left he hgs
  have hb := quadratic_bound_at cap s (s+w) (coeff a s w).1 (coeff a s w).2 D (G*S)
    hd (by omega) hsl hsr hc
  have mulBound := Int.le_trans hh hb
  change (G*S)*(G*four D A S) ≤ (20*M*G*G)*D*D at mulBound
  apply Classical.byContradiction; intro hnot
  have bad : 20*M*D*D < S*four D A S := by omega
  have hx := Int.mul_lt_mul_of_pos_left bad (Int.mul_pos hg hg)
  grind only





def checkWith (test : Int → Int → Int → Bool) : Nat → Int → Int → Int → Bool
  | fuel,a,s,w =>
    if 20*G < a+s || s+w < 5*G then true else
    if test a s w then true else
    match fuel with
    | 0 => false
    | n+1 =>
      let h := w/2
      decide (w=2*h) && checkWith test n a s h && checkWith test n (a+h) s h &&
        checkWith test n a (s+h) h && checkWith test n (a+h) (s+h) h

theorem checkWith_sound {P : Prop} (test : Int → Int → Int → Bool) (fuel : Nat) (a s w D A S : Int)
    (hd : 0 < D) (_ha : 0 ≤ A) (hs : 5*D ≤ S) (h2 : A+S ≤ 20*D)
    (leaf : ∀ a s w : Int, 0 < w → a*D ≤ G*A → G*A ≤ (a+w)*D →
      s*D ≤ G*S → G*S ≤ (s+w)*D → test a s w = true → P)
    (hw : 0 < w) (hal : a*D ≤ G*A) (har : G*A ≤ (a+w)*D)
    (hsl : s*D ≤ G*S) (hsr : G*S ≤ (s+w)*D) (hc : checkWith test fuel a s w = true) :
    P := by
  have hg : 0 < G := by decide
  induction fuel generalizing a s w with
  | zero =>
    rw [checkWith] at hc
    split at hc
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · have hn := Int.mul_lt_mul_of_pos_right h hd
        have hb := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hg)
        grind only
      · have hn := Int.mul_lt_mul_of_pos_right h hd
        have hb := Int.mul_le_mul_of_nonneg_left hs (Int.le_of_lt hg)
        grind only
    · split at hc
      · exact leaf _ _ _ hw hal har hsl hsr ‹_›
      · contradiction
  | succ n ih =>
    rw [checkWith] at hc
    split at hc
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · have hn := Int.mul_lt_mul_of_pos_right h hd
        have hb := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hg)
        grind only
      · have hn := Int.mul_lt_mul_of_pos_right h hd
        have hb := Int.mul_le_mul_of_nonneg_left hs (Int.le_of_lt hg)
        grind only
    · split at hc
      · exact leaf _ _ _ hw hal har hsl hsr ‹_›
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨hw2,h00⟩,h10⟩,h01⟩,h11⟩ := hc
        have hp : 0 < w/2 := by omega
        have ha2 : (a+w/2+w/2)*D = (a+w)*D := by congr 1; omega
        have hs2 : (s+w/2+w/2)*D = (s+w)*D := by congr 1; omega
        rcases Int.le_total (G*A) ((a+w/2)*D) with hA | hA <;>
          rcases Int.le_total (G*S) ((s+w/2)*D) with hS | hS
        · exact ih a s (w/2) hp hal hA hsl hS h00
        · exact ih a (s+w/2) (w/2) hp hal hA hS (hs2 ▸ hsr) h01
        · exact ih (a+w/2) s (w/2) hp hA (ha2 ▸ har) hsl hS h10
        · exact ih (a+w/2) (s+w/2) (w/2) hp hA (ha2 ▸ har) hS (hs2 ▸ hsr) h11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in

theorem rectangles_checked : checkWith leafOK 16 0 0 65536 = true := by decide +kernel

theorem progression_bound (D A S : Int) (hd : 0 < D) (ha : 0 ≤ A)
    (hs : 5*D ≤ S) (h2 : A+S ≤ 20*D) :
    S*(value D A + value D (A+S) + value D (A+2*S) + value D (A+3*S))
        ≤ 20 * 10010 * D * D := by
  apply checkWith_sound leafOK 16 0 0 65536 D A S hd ha hs h2
    (fun _ _ _ => leaf_sound _ _ _ _ _ _ hd ha (by omega)) (by decide) <;>
    first | exact rectangles_checked | (unfold G; omega)

end Myerson.Grid

/-!
Sharper rectangle certificate for the manuscript constant. Near its maximizing
lattices, opposite slopes bound the first two summands by a single affine
function of the spacing. Completing the square treats the vertex exactly.
-/

namespace Myerson.Grid

private abbrev numerator : Int := 1818425449
private abbrev denominator : Int := 181840
private abbrev sharpCap : Int := 20*numerator*G*G

private def sharpOrdinary (a s w : Int) : Bool :=
  let pb := coeff a s w
  bernsteinAt sharpCap s (s+w) (denominator*pb.1) (denominator*pb.2)

private theorem ordinary_sound (a s w D A S : Int) (hd : 0 < D) (ha : 0 ≤ A) (hs : 0 ≤ S)
    (hw : 0 < w) (hal : a*D ≤ G*A) (har : G*A ≤ (a+w)*D)
    (hsl : s*D ≤ G*S) (hsr : G*S ≤ (s+w)*D) (hc : sharpOrdinary a s w = true) :
    denominator*(S*four D A S) ≤ 20*numerator*D*D := by
  have he := coeff_upper a s w D A S hd ha hs hal har hsl hsr
  have hg : 0 < G := by decide
  have hgs := Int.mul_nonneg (Int.le_of_lt hg) hs
  have hden : 0 ≤ denominator := by decide
  have hh := Int.mul_le_mul_of_nonneg_left he (Int.mul_nonneg hden hgs)
  have hb := quadratic_bound_at sharpCap s (s+w) (denominator*(coeff a s w).1)
    (denominator*(coeff a s w).2) D (G*S) hd (by omega) hsl hsr hc
  apply Classical.byContradiction; intro hnot
  have bad : 20*numerator*D*D < denominator*(S*four D A S) := by omega
  have hx := Int.mul_lt_mul_of_pos_left bad (Int.mul_pos hg hg)
  grind only

private def tangentCap (k a s w : Int) : Int :=
  (lineWith k a (min (a+w) (20*G))).2 +
  (lineWith (-k) (a+s) (min (a+w+(s+w)) (20*G))).2 +
  (lineWith 0 (a+2*s) (a+w+2*(s+w))).2 +
  (lineWith 0 (a+3*s) (a+w+3*(s+w))).2

private def tangentOK (k a s w : Int) : Bool :=
  let c := tangentCap k a s w
  decide (denominator*c*c ≤ 4*k*sharpCap)

private theorem clipped {x l r d : Int} (hr : x ≤ r*d) (hl : x ≤ l*d) :
    x ≤ min r l*d := by
  rcases Int.le_total r l with h | h
  · rw [Int.min_eq_left h]; exact hr
  · rw [Int.min_eq_right h]; exact hl

private theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem tangent_sound (k a s w D A S : Int) (hk : 0 < k) (hd : 0 < D)
    (ha : 0 ≤ A) (hs : 0 ≤ S) (h2 : A+S ≤ 20*D)
    (hal : a*D ≤ G*A) (har : G*A ≤ (a+w)*D)
    (hsl : s*D ≤ G*S) (hsr : G*S ≤ (s+w)*D) (hc : tangentOK k a s w = true) :
    denominator*(S*four D A S) ≤ 20*numerator*D*D := by
  have hg : 0 < G := by decide
  have htop := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hg)
  have hpos := Int.mul_nonneg (Int.le_of_lt hg) hs
  have h₀ := line_upper_slope k a (min (a+w) (20*G)) D A hd ha hal
    (clipped har (by grind only))
  have h₁ := line_upper_slope (-k) (a+s) (min (a+w+(s+w)) (20*G)) D (A+S)
    hd (by omega) (by grind only) (clipped (by grind only) (by grind only))
  have h₂ := line_upper_slope 0 (a+2*s) (a+w+2*(s+w)) D (A+2*S) hd (by omega)
    (by grind only) (by grind only)
  have h₃ := line_upper_slope 0 (a+3*s) (a+w+3*(s+w)) D (A+3*S) hd (by omega)
    (by grind only) (by grind only)
  have hsum : G*four D A S ≤ tangentCap k a s w*D-k*(G*S) := by
    dsimp only [lineWith, Prod.fst, Prod.snd] at h₀ h₁ h₂ h₃
    unfold tangentCap four
    dsimp only [lineWith, Prod.snd]
    grind only
  let c := tangentCap k a s w
  have he : 0 ≤ c*D-k*(G*S)-G*four D A S := by dsimp [c]; omega
  have hden : 0 < denominator := by decide
  have hk4 : 0 < 4*k := by omega
  have he1 := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hk4) hpos) he
  have he2 := square_nonneg (2*k*(G*S) - c*D)
  have hi : (4*k*(G*S))*(c*D-k*(G*S)-G*four D A S) +
      (2*k*(G*S)-c*D)*(2*k*(G*S)-c*D) =
      c*c*D*D-4*k*(G*S)*(G*four D A S) := by grind only
  have hp : 4*k*(G*S)*(G*four D A S) ≤ c*c*D*D := by omega
  have hp' := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_lt hden)
  have hn : denominator*c*c ≤ 4*k*sharpCap := of_decide_eq_true hc
  have hb := Int.mul_le_mul_of_nonneg_right hn (square_nonneg D)
  apply Classical.byContradiction; intro hnot
  have bad : 20*numerator*D*D < denominator*(S*four D A S) := by omega
  have hx := Int.mul_lt_mul_of_pos_left bad (Int.mul_pos hk4 (Int.mul_pos hg hg))
  grind only

private def sharpLeaf (a s w : Int) : Bool :=
  (decide (8*G ≤ s ∧ s ≤ 11*G ∧ 2*G ≤ a ∧ a ≤ 9*G) && tangentOK 2273 a s w) ||
  (decide (8*G ≤ s ∧ s ≤ 13*G) && tangentOK 1600 a s w) || sharpOrdinary a s w

private theorem sharpLeaf_sound (a s w D A S : Int) (hd : 0 < D) (ha : 0 ≤ A) (hs : 0 ≤ S)
    (h2 : A+S ≤ 20*D) (hw : 0 < w) (hal : a*D ≤ G*A) (har : G*A ≤ (a+w)*D)
    (hsl : s*D ≤ G*S) (hsr : G*S ≤ (s+w)*D) (hc : sharpLeaf a s w = true) :
    denominator*(S*four D A S) ≤ 20*numerator*D*D := by
  simp only [sharpLeaf, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with (⟨_,h⟩ | ⟨_,h⟩) | h
  · exact tangent_sound _ _ _ _ _ _ _ (by decide) hd ha hs h2 hal har hsl hsr h
  · exact tangent_sound _ _ _ _ _ _ _ (by decide) hd ha hs h2 hal har hsl hsr h
  · exact ordinary_sound _ _ _ _ _ _ hd ha hs hw hal har hsl hsr h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in

private theorem sharp_rectangles_checked : checkWith sharpLeaf 16 0 0 65536 = true := by decide +kernel

theorem progression_bound_sharp (D A S : Int) (hd : 0 < D) (ha : 0 ≤ A)
    (hs : 5*D ≤ S) (h2 : A+S ≤ 20*D) :
    (181840:Int)*(S*four D A S) ≤ 20*1818425449*D*D := by
  apply checkWith_sound sharpLeaf 16 0 0 65536 D A S hd ha hs h2
    (fun _ _ _ => sharpLeaf_sound _ _ _ _ _ _ hd ha (by omega) h2) (by decide) <;>
    first | exact sharp_rectangles_checked | (unfold G; omega)

end Myerson.Grid

/-! The homogeneous integer spline on the grid agrees with the finite
midpoint weights at every sampling position, including the zero tail. -/

namespace Myerson.Grid

open Myerson.Mass (midpoint height)

private theorem height_tail {k : Nat} (h : 20 ≤ k) : height k = 0 := by
  by_cases he : k = 20
  · subst k; decide
  · unfold height
    rw [List.getElem?_eq_none (by change 21 ≤ k; omega)]
    rfl

theorem value_midpoint (n j : Nat) (hn : 0 < n) :
    value (2*(n : Int)) (2*(j : Int)+1) = midpoint n j := by
  let k := j/n
  let r := j%n
  have hn' : 0 < (2*(n:Int)) := by omega
  have hr : r < n := Nat.mod_lt _ hn
  have hj : (j:Int) = (r:Int)+(n:Int)*(k:Int) := by
    exact_mod_cast (Nat.mod_add_div j n).symm
  have hd : (2*(j:Int)+1)/(2*(n:Int)) = (k:Int) := by
    apply (Int.ediv_eq_iff_of_pos hn').mpr
    rw [hj]; constructor <;> grind
  have hs : seg (2*(n:Int)) (2*(j:Int)+1) = min 20 k := by simp [seg, hd]
  unfold value
  rw [hs]
  change slope (min 20 k)*(2*(j:Int)+1) + intercept (min 20 k)*(2*(n:Int)) =
    (2*(n:Int) - (2*(r:Int)+1))*height k + (2*(r:Int)+1)*height (k+1)
  by_cases hk : k ≤ 20
  · rw [Nat.min_eq_right hk]
    unfold slope intercept
    rw [hj]
    grind [slope]
  · rw [Nat.min_eq_left (by omega), height_tail (k:=k) (by omega),
      height_tail (k:=k+1) (by omega)]
    have hs20 : slope 20 = 0 := by decide +kernel
    have hi20 : intercept 20 = 0 := by decide +kernel
    simp [hs20, hi20]

/-- Specialize the homogeneous four-point grid estimate to a single
translated integer residue class and remove the common factor of forty. -/
theorem four_of_scaled_progression (den num : Int)
    (grid : ∀ (D A S : Int), 0 < D → 0 ≤ A → 5*D ≤ S → A+S ≤ 20*D →
      den*(S*(value D A + value D (A+S) + value D (A+2*S) + value D (A+3*S))) ≤ 20*num*D*D)
    (n b m r : Nat) (hn : 0 < n) (hb : 0 < b) (hbnd : b+m ≤ n)
    (_hm : 0 < m) (hbig : n < 4*m) (hr : r < 20) (_hfirst : b ≤ m) :
    den*((m : Int)*(midpoint n ((b-1)*20+r) + midpoint n ((b+m-1)*20+r) +
      midpoint n ((b+2*m-1)*20+r) + midpoint n ((b+3*m-1)*20+r))) ≤
      2*(n:Int)*(n:Int)*num := by
  let D := 2*(n:Int)
  let A := 40*((b:Int)-1)+2*(r:Int)+1
  let S := 40*(m:Int)
  have bound := grid D A S (by dsimp [D]; omega) (by dsimp [A]; omega)
    (by dsimp [D, S]; omega) (by dsimp [A, S, D]; omega)
  have coord (p : Nat) (hp : 0 < p) :
      2*(((p-1)*20+r : Nat):Int)+1 = 40*((p:Int)-1)+2*(r:Int)+1 := by
    push_cast
    omega
  have eq0 : value D A = midpoint n ((b-1)*20+r) := by
    rw [← value_midpoint n _ hn, coord b hb]
  have eq1 : value D (A+S) = midpoint n ((b+m-1)*20+r) := by
    rw [← value_midpoint n _ hn, coord (b+m) (by omega)]
    congr 1
    dsimp [A, S]; push_cast; omega
  have eq2 : value D (A+2*S) = midpoint n ((b+2*m-1)*20+r) := by
    rw [← value_midpoint n _ hn, coord (b+2*m) (by omega)]
    congr 1
    dsimp [A, S]; push_cast; omega
  have eq3 : value D (A+3*S) = midpoint n ((b+3*m-1)*20+r) := by
    rw [← value_midpoint n _ hn, coord (b+3*m) (by omega)]
    congr 1
    dsimp [A, S]; push_cast; omega
  rw [eq0, eq1, eq2, eq3] at bound
  dsimp [S, D] at bound
  grind only

theorem four_of_progression
    (grid : ∀ (D A S : Int), 0 < D → 0 ≤ A → 5*D ≤ S → A+S ≤ 20*D →
      S*(value D A + value D (A+S) + value D (A+2*S) + value D (A+3*S)) ≤ 20*10010*D*D)
    (n b m r : Nat) (hn : 0 < n) (hb : 0 < b) (hbnd : b+m ≤ n)
    (hm : 0 < m) (hbig : n < 4*m) (hr : r < 20) (hfirst : b ≤ m) :
    (m : Int)*(midpoint n ((b-1)*20+r) + midpoint n ((b+m-1)*20+r) +
      midpoint n ((b+2*m-1)*20+r) + midpoint n ((b+3*m-1)*20+r)) ≤
      2*(n:Int)*(n:Int)*10010 := by
  simpa only [Int.one_mul] using four_of_scaled_progression 1 10010
    (by simpa only [Int.one_mul] using grid) n b m r hn hb hbnd hm hbig hr hfirst

end Myerson.Grid

/-!
Averaging the twenty midpoint phases preserves each residue class bound.
Refining the smaller moduli then gives the bound for every eligible class.
-/

namespace Myerson.Average

open Myerson.Mass (isum midpoint pointWeight)
open Myerson.Class (first)

private theorem isum_succ (n : Nat) (f : Nat → Int) :
    isum (n+1) f = isum n f + f n := by simp [isum, List.range_succ]

private theorem sum_four_bounds (t : Nat) (A B C D : Nat → Int) (m budget : Int)
    (h : ∀ r < t, m*(A r + B r + C r + D r) ≤ budget) :
    m*(isum t A + isum t B + isum t C + isum t D) ≤ (t : Int)*budget := by
  induction t with
  | zero => simp [isum]
  | succ t ih =>
    have hp := ih (fun r hr => h r (by omega))
    have he := h t (by omega)
    simp only [isum_succ, Int.natCast_succ]
    grind

/-- The four relevant lattice points, for one fixed midpoint phase. -/
private def FourMidpoints (den num : Int) : Prop :=
  ∀ (n b m r : Nat), 0 < n → 0 < b → b + m ≤ n → 0 < m → n < 4*m →
    r < 20 → b ≤ m →
      den*((m : Int) * (midpoint n ((b-1)*20+r) + midpoint n ((b+m-1)*20+r) +
        midpoint n ((b+2*m-1)*20+r) + midpoint n ((b+3*m-1)*20+r))) ≤
      2*(n : Int)*(n : Int)*num

private theorem class_bound_from_four (den num : Int) (hd : 0 < den)
    (four : FourMidpoints den num) (n a m : Nat)
    (hn : 0 < n) (hm : 0 < m) (hh : MyersonSplit.TwoHits n a m) :
    den*((m : Int)*MyersonSplit.mass n (fun x => pointWeight n (x-1)) a m) ≤
      40*(n : Int)*(n : Int)*num := by
  apply MyersonSplit.all_of_large_scaled n _ den _ _ a m hm hh
  intro a m hm ha hbig htwo
  let b := first a m
  have hb : 0 < b := Myerson.Class.first_pos hm
  have hbm : b ≤ m := by dsimp [b, first]; split <;> omega
  have hbnd : b + m ≤ n := Myerson.Class.second_le n a m hbig hm htwo
  have h4 := Myerson.Class.mass_le_four n a m (fun x => pointWeight n (x-1)) hbig hm
    (fun x => Myerson.Mass.pointWeight_nonneg n (x-1) hn)
  change MyersonSplit.mass n _ a m ≤ pointWeight n (b-1) + pointWeight n (b+m-1) +
    pointWeight n (b+2*m-1) + pointWeight n (b+3*m-1) at h4
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_left h4 (Int.natCast_nonneg m)) (Int.le_of_lt hd))
  have summed := sum_four_bounds 20
    (fun r => midpoint n ((b-1)*20+r)) (fun r => midpoint n ((b+m-1)*20+r))
    (fun r => midpoint n ((b+2*m-1)*20+r)) (fun r => midpoint n ((b+3*m-1)*20+r))
    (den*(m : Int)) (2*(n : Int)*(n : Int)*num)
    (fun r hr => by simpa only [Int.mul_assoc] using four n b m r hn hb hbnd hm hbig hr hbm)
  change (den*(m : Int))*(pointWeight n (b-1) + pointWeight n (b+m-1) +
    pointWeight n (b+2*m-1) + pointWeight n (b+3*m-1)) ≤ _ at summed
  grind

/-- Certified bound for every positive interval length and valid cover. -/
theorem lower_heft_exact
    (n : Nat) (cs : List (Nat × Nat)) (hn : 0 < n) (hv : Heft.valid n cs) :
    (392496 / 400400 : Rat) ≤ Heft.heft cs :=
  Heft.exact_of_class_bounds n cs hn
    (fun a m hm ht => by
      simpa only [Int.one_mul] using class_bound_from_four 1 10010 (by decide)
        (Grid.four_of_scaled_progression 1 10010 (by simpa only [Int.one_mul] using Grid.progression_bound))
        n a m hn hm ht) hv

/-- Myerson's low-heft question has a negative answer. -/
theorem lower_heft
    (n : Nat) (cs : List (Nat × Nat)) (hn : 0 < n) (hv : Heft.valid n cs) :
    (49 / 50 : Rat) ≤ Heft.heft cs :=
  Rat.le_trans (by decide +kernel) (lower_heft_exact n cs hn hv)

/-- The manuscript's exact rational lower bound holds at every positive length. -/
theorem sharp_lower_heft
    (n : Nat) (cs : List (Nat × Nat)) (hn : 0 < n) (hv : Heft.valid n cs) :
    (1784286816 / 1818425449 : Rat) ≤ Heft.heft cs :=
  Heft.sharp_of_class_bounds n cs hn
    (fun a m hm ht => class_bound_from_four 181840 1818425449 (by decide)
      (Grid.four_of_scaled_progression 181840 1818425449 Grid.progression_bound_sharp)
      n a m hn hm ht) hv

end Myerson.Average

namespace OMA.S_myerson_interval_cover_low_heft

/-- The exact certified lower bound for every valid cover of 1 through n. -/
theorem lower_bound (n : Nat) (cs : List (Nat × Nat)) (hn : 0 < n) (hv : valid n cs) :
    (1784286816 / 1818425449 : Rat) ≤ heft cs :=
  Myerson.Average.sharp_lower_heft n cs hn hv

/-- Myerson's fourth question, lower-threshold half. -/
theorem no_low_heft_cover :
    ¬ ∃ (n : Nat) (cs : List (Nat × Nat)), 0 < n ∧ valid n cs ∧ heft cs < (49 / 50 : Rat) := by
  intro ⟨n, cs, hn, hv, hlt⟩
  have h := Rat.le_trans (lower_bound n cs hn hv) (Rat.le_of_lt hlt)
  exact (by decide +kernel : ¬ (1784286816 / 1818425449 : Rat) ≤ 49 / 50) h

#print axioms lower_bound
#print axioms no_low_heft_cover

end OMA.S_myerson_interval_cover_low_heft
