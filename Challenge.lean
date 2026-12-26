module

public import Std

@[expose] public section
section -- Counts
namespace Dicyclic.Counts
private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum
structure Domain (X : Type) where
  items : List X
  distinct : items.Nodup
  complete : ∀ x : X, x ∈ items
namespace Domain
variable {X Y : Type}
def sum (A : Domain X) (f : X → Nat) := (A.items.map f).sum
def count [DecidableEq Y] (A : Domain X) (t : X → Y) (p : X → Bool) (y : Y) := A.sum (fun x => if t x = y ∧ p x = true then 1 else 0)
end Domain
namespace Domain
open Lean.Grind
variable {X Y Z : Type}
def card (A : Domain X) := A.sum fun _ => 1
variable [IntModule X] [IntModule Y] [DecidableEq X] [DecidableEq Y]
end Domain
structure Model (S T : Type) [DecidableEq T] where
  points : Domain S
  shapes : Domain T
  tag : S → T
  rep : T → S
  rep_tag : ∀ t, tag (rep t) = t
  below : S → S → Bool
  top : S
  below_top : ∀ x, below x top = true
  refl : ∀ x, below x x = true
  join : S → S → S
  join_le : ∀ u v x, below (join u v) x = true ↔ below u x = true ∧ below v x = true
  order : T → Nat
  strict : ∀ x y, below x y = true → x ≠ y → order (tag x) < order (tag y)
  homogeneous : ∀ x y, tag x = tag y → ∀ t,
    points.count tag (fun u => below u x) t = points.count tag (fun u => below u y) t
  index : T → Nat
  positive : ∀ t, 0 < index t
  divides : ∀ x y, below x y = true → index (tag y) ∣ index (tag x)
namespace Model
variable {S T : Type} [DecidableEq T] (M : Model S T)
def n (a b : T) := M.points.count M.tag (fun u => M.below u (M.rep a)) b
def wt (u : S) := M.index (M.tag u)
variable [DecidableEq S]
def fiber (f : S → S → Nat) (d : S) := M.points.sum fun u => M.points.sum fun v => if M.join u v = d then f u v else 0
def mass (d : S) := M.fiber (fun u v => M.wt u * M.wt v) d
def F (t : T) := M.mass (M.rep t)
def properSum (t : T) := M.shapes.sum (fun b => M.n t b * (if M.order b < M.order t then M.F b else 0))
def allPairs (t : T) := (M.shapes.sum fun b => M.n t b * M.index b) ^ 2
def above (d : S) := M.points.sum fun e => if M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d) then 1 else 0
def chainFactor (t : T) := M.n (M.tag M.top) t + M.shapes.sum (fun b => M.n (M.tag M.top) b * (if M.order b = 2 * M.order t then M.n b t else 0))
def scale (u v : S) := M.wt u * M.wt v / M.wt (M.join u v)
end Model
namespace Model
open Lean.Grind
variable {S T : Type} [DecidableEq T] (M : Model S T) (Q : S → Type)
    [∀ d, IntModule (Q d)] [∀ d, DecidableEq (Q d)]
def doubleZero {X : Type} [IntModule X] [DecidableEq X] (x : X) : Nat := if x + x = 0 then 1 else 0
def invElt {X : Type} [IntModule X] (x : X) : Prop := x + x = 0 ∧ x ≠ 0
def covers (d e : S) : Prop := M.below d e = true ∧ M.order (M.tag e) = 2 * M.order (M.tag d)
instance {X : Type} [IntModule X] [DecidableEq X] (x : X) : Decidable (invElt x) := by
  unfold invElt
  infer_instance
instance (d e : S) : Decidable (M.covers d e) := by
  unfold covers
  infer_instance
structure Quotients where
  space : ∀ d, Domain (Q d)
  cardinality : ∀ d, (space d).card = M.wt d
  project : ∀ u d, M.below u d = true → Q u → Q d
  additive : ∀ u d h x y, project u d h (x + y) = project u d h x + project u d h y
  onto : ∀ u d h t, ∃ x, project u d h x = t
  link : ∀ d, Q d → S → Prop
  link_dec : ∀ d x e, Decidable (link d x e)
  link_range : ∀ d x e, link d x e → invElt x ∧ M.covers d e
  link_up : ∀ d x, invElt x → ∃ e, ∀ f, link d x f ↔ e = f
  link_down : ∀ d e, M.covers d e → ∃ x, ∀ y, link d y e ↔ x = y
variable {M Q} (L : M.Quotients Q)
def Quotients.good (u v : S) : Nat := (L.space u).sum fun x => (L.space v).sum fun y => doubleZero (L.project u (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).1 x - L.project v (M.join u v) ((M.join_le _ _ _).mp (M.refl _)).2 y)
variable [DecidableEq S]
end Model
end Dicyclic.Counts
end
section -- Groups
namespace Dicyclic.Inversion
open Lean.Grind
variable {A : Type} [IntModule A]
def mul (z : A) : A × Bool → A × Bool → A × Bool
  | (a, false), (b, i) => (a + b, i)
  | (a, true), (b, false) => (a - b, true)
  | (a, true), (b, true) => (a - b + z, false)
def inv (z : A) : A × Bool → A × Bool
  | (a, false) => (-a, false)
  | (a, true) => (a + z, true)
variable {z : A}
structure Sub (z : A) (H : A × Bool → Prop) : Prop where
  one : H (0, false)
  mul_mem : ∀ {a b}, H a → H b → H (mul z a b)
  inv_mem : ∀ {a}, H a → H (inv z a)
structure Base (U : A → Prop) : Prop where
  zero : U 0
  plus : ∀ {a b}, U a → U b → U (a + b)
  neg : ∀ {a}, U a → U (-a)
variable {U V : A → Prop} {H K : A × Bool → Prop} {x y : A}
theorem Base.minus (hU : Base U) {a b} (ha : U a) (hb : U b) : U (a - b) := by sorry
def trace (H : A × Bool → Prop) (a : A) : Prop := H (a, false)
def inner (U : A → Prop) : A × Bool → Prop
  | (a, false) => U a
  | (_, true) => False
def outer (U : A → Prop) (x : A) : A × Bool → Prop
  | (a, false) => U a
  | (a, true) => U (a - x)
theorem inner_sub (z : A) (hU : Base U) : Sub z (inner U) := by sorry
def SetProd (z : A) (H K : A × Bool → Prop) (g : A × Bool) : Prop := ∃ a b, H a ∧ K b ∧ mul z a b = g
def Permutes (z : A) (H K : A × Bool → Prop) : Prop := ∀ g, SetProd z H K g ↔ SetProd z K H g
def SumMem (U V : A → Prop) (d : A) : Prop := ∃ u v, U u ∧ V v ∧ u + v = d
def generated (z : A) (g w : A × Bool) : Prop := ∀ L, Sub z L → L g → L w
def Cyclic (z : A) (H : A × Bool → Prop) : Prop := ∃ g, H = generated z g
def squareSpan (z a : A) : Prop := a = 0 ∨ a = z
theorem squareSpan_base (hz : z + z = 0) : Base (squareSpan z) := by sorry
structure Projection (z : A) (B : Type) [IntModule B] where
  map : A → B
  surj : ∀ b, ∃ a, map a = b
  plus : ∀ a a', map (a + a') = map a + map a'
  kernel : ∀ a, map a = 0 ↔ squareSpan z a
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
theorem map_zero : p.map 0 = 0 := by sorry
theorem map_neg (a : A) : p.map (-a) = -p.map a := by sorry
def pre (S : B → Prop) (a : A) : Prop := S (p.map a)
def image (U : A → Prop) (b : B) : Prop := ∃ a, U a ∧ p.map a = b
theorem pre_base (hS : Base S) : Base (p.pre S) := by sorry
theorem image_base (hU : Base U) : Base (p.image U) := by sorry
def label (S : B → Prop) (b : B) : A × Bool → Prop
  | (a, false) => S (p.map a)
  | (a, true) => S (p.map a - b)
theorem label_eq_iff (hS : Base S) (b c : B) : p.label S b = p.label T c ↔ S = T ∧ S (b - c) := by sorry
def point (b : B) : A × Bool → Prop := p.label (fun t => t = 0) b
end Projection
namespace Base
theorem int_mem (hU : Base U) (n : Int) (hx : U x) : U (n • x) := by sorry
def congruence (hU : Base U) : Setoid A where
  r a b := U (a - b)
  iseqv := by
    constructor
    · intro a
      rw [AddCommGroup.sub_self]
      exact hU.zero
    · intro a b hab
      rw [← AddCommGroup.neg_sub]
      exact hU.neg hab
    · intro a b c hab hbc
      rw [show a - c = (a - b) + (b - c) by grind -abstractProof]
      exact hU.plus hab hbc
def Factor (hU : Base U) := Quotient hU.congruence
def coset (hU : Base U) (a : A) : hU.Factor := Quotient.mk hU.congruence a
def scale (hU : Base U) (n : Int) : hU.Factor → hU.Factor :=
  Quotient.lift (s := hU.congruence) (fun a => hU.coset (n • a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (n • a - n • b)
    rw [← IntModule.zsmul_sub]
    exact hU.int_mem n h)
instance factorModule (hU : Base U) : IntModule hU.Factor where
  zero := hU.coset 0
  add := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a + b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a + b - (a' + b'))
      rw [show a + b - (a' + b') = (a - a') + (b - b') by grind -abstractProof]
      exact hU.plus ha hb)
  neg := Quotient.lift (s := hU.congruence) (fun a => hU.coset (-a)) (by
    intro a b h
    apply Quotient.sound (s := hU.congruence)
    change U (-a - -b)
    rw [show -a - -b = -(a - b) by grind -abstractProof]
    exact hU.neg h)
  sub := Quotient.lift₂ (s₁ := hU.congruence) (s₂ := hU.congruence)
    (fun a b => hU.coset (a - b)) (by
      intro a b a' b' ha hb
      apply Quotient.sound (s := hU.congruence)
      change U (a - b - (a' - b'))
      rw [show a - b - (a' - b') = (a - a') - (b - b') by grind -abstractProof]
      exact hU.minus ha hb)
  zsmul := ⟨hU.scale⟩
  nsmul := ⟨fun n => hU.scale n⟩
  add_zero a := Quotient.inductionOn a (fun x => congrArg hU.coset (AddCommMonoid.add_zero x))
  add_comm a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommMonoid.add_comm x y))
  add_assoc a b c := Quotient.inductionOn₃ a b c
    (fun x y t => congrArg hU.coset (AddCommMonoid.add_assoc x y t))
  neg_add_cancel a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (AddCommGroup.neg_add_cancel x))
  sub_eq_add_neg a b := Quotient.inductionOn₂ a b
    (fun x y => congrArg hU.coset (AddCommGroup.sub_eq_add_neg x y))
  zero_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.zero_zsmul x))
  one_zsmul a := Quotient.inductionOn a (fun x => congrArg hU.coset (IntModule.one_zsmul x))
  add_zsmul n m a := Quotient.inductionOn a
    (fun x => congrArg hU.coset (IntModule.add_zsmul n m x))
  zsmul_natCast_eq_nsmul _ _ := rfl
theorem coset_eq_iff (hU : Base U) (a b : A) : hU.coset a = hU.coset b ↔ U (a - b) := by sorry
end Base
def canonical (hz : z + z = 0) : Projection z (squareSpan_base hz).Factor where
  map := (squareSpan_base hz).coset
  surj b := Quotient.inductionOn b (fun a => ⟨a, rfl⟩)
  plus _ _ := rfl
  kernel a := by
    change (squareSpan_base hz).coset a = (squareSpan_base hz).coset 0 ↔ squareSpan z a
    rw [Base.coset_eq_iff, show a - 0 = a by grind -abstractProof]
namespace Base
theorem join (hU : Base U) (hV : Base V) : Base (SumMem U V) := by sorry
theorem left_in (hV : Base V) (a : A) (ha : U a) : SumMem U V a := by sorry
theorem right_in (hU : Base U) (a : A) (ha : V a) : SumMem U V a := by sorry
theorem join_le_iff {D : A → Prop} (hU : Base U) (hV : Base V) (hD : Base D) : (∀ a, SumMem U V a → D a) ↔ (∀ a, U a → D a) ∧ (∀ a, V a → D a) := by sorry
def project (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) : hU.Factor → hV.Factor := Quotient.lift (s := hU.congruence) hV.coset (fun a b h => (hV.coset_eq_iff a b).mpr (le _ h))
theorem project_add (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (q r : hU.Factor) : hU.project hV le (q + r) = hU.project hV le q + hU.project hV le r := by sorry
theorem project_onto (hU : Base U) (hV : Base V) (le : ∀ a, U a → V a) (t : hV.Factor) : ∃ q, hU.project hV le q = t := by sorry
end Base
namespace Projection
variable {B : Type} [IntModule B] (p : Projection z B)
variable {S T : B → Prop}
def extLabel (hS : Base S) : hS.Factor → (A × Bool → Prop) := Quotient.lift (s := hS.congruence) (p.label S) (fun b c h => (p.label_eq_iff hS b c).mpr ⟨rfl, h⟩)
theorem extLabel_injective (hS : Base S) (q r : hS.Factor) : p.extLabel hS q = p.extLabel hS r ↔ q = r := by sorry
theorem extLabel_permutes_iff (hS : Base S) (hT : Base T) (q : hS.Factor) (r : hT.Factor) :
    Permutes z (p.extLabel hS q) (p.extLabel hT r) ↔
      let hD := hS.join hT
      let d := hS.project hD hT.left_in q - hT.project hD hS.right_in r
      d + d = 0 := by sorry
end Projection
namespace Lattice
open Dicyclic.Counts
open scoped Classical
variable {B T : Type} [IntModule B] [DecidableEq T]
abbrev Point (B : Type) [IntModule B] := {S : B → Prop // Base S}
abbrev Space (s : Point B) := s.property.Factor
noncomputable def ind (S : B → Prop) (a : B) := if S a then 1 else 0
def two (s : Point B) (q : Space s) (a : B) : Prop := squareSpan q (s.property.coset a)
structure Presentation (M : Model (Point B) T) where
  carrier : Domain B
  spaces : ∀ s : Point B, Domain (Space s)
  below : ∀ s t, M.below s t = true ↔ ∀ a, s.val a → t.val a
  order : ∀ s, M.order (M.tag s) = carrier.sum (ind s.val)
  index : ∀ s, (spaces s).card = M.wt s
def related (s : Point B) (q : Space s) (t : Point B) : Prop := Model.invElt q ∧ t.val = two s q
theorem up (s : Point B) (q : Space s) (hq : Model.invElt q) : ∃ t, ∀ f, related s q f ↔ t = f := by sorry
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
include D
theorem related_range (s : Point B) (q : Space s) (t : Point B) (h : related s q t) : Model.invElt q ∧ M.covers s t := by sorry
theorem down (s t : Point B) (ht : M.covers s t) : ∃ q, ∀ r, related s r t ↔ q = r := by sorry
noncomputable def quotients : M.Quotients Space where
  space := D.spaces
  cardinality := D.index
  project s t h := s.property.project t.property ((D.below _ _).mp h)
  additive s t h := s.property.project_add t.property ((D.below _ _).mp h)
  onto s t h := s.property.project_onto t.property ((D.below _ _).mp h)
  link := related
  link_dec _ _ _ := inferInstance
  link_range := D.related_range
  link_up := up
  link_down := D.down
variable (p : Projection z B)
end Presentation
abbrev Family (A : Type) := ((A × Bool → Prop) → Nat) → Nat
noncomputable def indicator (z : A) (H K : A × Bool → Prop) := if Permutes z H K then 1 else 0
noncomputable def pairs (z : A) (F : Family A) := F (fun H => F (indicator z H))
def combined (I O : Family A) : Family A := fun f => I f + O f
def inside {select : Point A → Prop} (I : Domain {s : Point A // select s}) : Family A := fun f => I.sum fun u => f (inner u.val.val)
structure Linear (O : Family A) (e : Nat) : Prop where
  plus : ∀ f g, O (fun K => f K + g K) = O f + O g
  const : ∀ n, O (fun _ => n) = e * n
variable {select : Point A → Prop} (I : Domain {s : Point A // select s})
variable (p : Projection z B)
def cyclicExt (L : Domain B) : Family A := fun f => L.sum (fun b => f (p.point b))
abbrev CyclicPoint (z : A) := {s : Point A // Cyclic z (inner s.val)}
namespace Presentation
variable {M : Model (Point B) T} (D : Presentation M)
def outside : Family A := fun f => M.points.sum fun s => (D.spaces s).sum fun q => f (p.extLabel s.property q)
def E (m : Model (Point B) T) := m.shapes.sum fun t => m.n (m.tag m.top) t * m.index t
end Presentation
def span (a t : A) : Prop := ∀ U, Base U → U a → U t
theorem inner_cyclic_iff (z : A) : Cyclic z (inner U) ↔ ∃ a, U = span a := by sorry
abbrev AllLabels (A B : Type) [IntModule A] [IntModule B] := Sum {_s : Point A // True} (Sigma (Space (B := B)))
abbrev CyclicLabels (z : A) (B : Type) := Sum (CyclicPoint z) B
def allGroup : AllLabels A B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr ⟨s, q⟩ => p.extLabel s.property q
def cyclicGroup : CyclicLabels z B → (A × Bool → Prop)
  | .inl u => inner u.val.val
  | .inr b => p.point b
end Lattice
end Dicyclic.Inversion
end
section -- GroupTypes
namespace Dicyclic.Types
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open scoped Classical
variable {X Y : Type}
theorem prune (l : List X) : ∃ r : List X, r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l := by sorry
noncomputable def enumerate (l : List X) (all : ∀ x, x ∈ l) : Domain X := ⟨Classical.choose (prune l), (Classical.choose_spec (prune l)).1, fun x => ((Classical.choose_spec (prune l)).2 x).mpr (all x)⟩
noncomputable def ontoDomain (d : Domain X) (f : X → Y) (hf : Function.Surjective f) :
    Domain Y :=
  enumerate (d.items.map f) (by
    intro y
    obtain ⟨x, rfl⟩ := hf y
    exact List.mem_map.mpr ⟨x, d.complete x, rfl⟩)
noncomputable def restrict (d : Domain X) (p : X → Prop) : Domain {x // p x} :=
  enumerate (d.items.filterMap (fun x => if h : p x then some ⟨x, h⟩ else none)) (by
    rintro ⟨x, hx⟩
    exact List.mem_filterMap.mpr ⟨x, d.complete x, by simp [hx]⟩)
def masks : List X → List (X → Prop)
  | [] => [fun _ => False]
  | x :: l => masks l ++ (masks l).map (fun p y => y = x ∨ p y)
theorem masks_cover (p : X → Prop) (l : List X) : ∃ q ∈ masks l, ∀ x, q x ↔ p x ∧ x ∈ l := by sorry
noncomputable def predicates (d : Domain X) : Domain (X → Prop) :=
  enumerate (masks d.items) (by
    intro p
    obtain ⟨q, hq, he⟩ := masks_cover p d.items
    have e : q = p := funext fun x => propext ((he x).trans (and_iff_left (d.complete x)))
    rwa [← e])
noncomputable def quotientDomain (d : Domain X) (s : Setoid X) : Domain (Quotient s) := ontoDomain d (Quotient.mk s) Quotient.exists_rep
theorem positive (d : Domain X) (x : X) : 0 < d.card := by sorry
theorem cardinal_eq (d e : Domain X) : d.card = e.card := by sorry
theorem uniform_divides [IntModule X] [IntModule Y] (d : Domain X) (e : Domain Y) (f : X → Y) (hp : ∀ x y, f (x + y) = f x + f y) (hs : Function.Surjective f) : e.card ∣ d.card := by sorry
variable {B : Type} [IntModule B] {s t u : Point B}
structure Hom (s t : Point B) where
  map : B → B
  mem : ∀ a, s.val a → t.val (map a)
  plus : ∀ a b, s.val a → s.val b → map (a+b) = map a + map b
structure Iso (s t : Point B) where
  f : Hom s t
  g : Hom t s
  left : ∀ a, s.val a → g.map (f.map a) = a
  right : ∀ a, t.val a → f.map (g.map a) = a
namespace Hom
def identity (s : Point B) : Hom s s := ⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩
def thenMap (f : Hom s t) (g : Hom t u) : Hom s u where
  map := g.map ∘ f.map
  mem a ha := g.mem _ (f.mem a ha)
  plus a b ha hb := by
    simp only [Function.comp_apply, f.plus a b ha hb, g.plus _ _ (f.mem a ha) (f.mem b hb)]
theorem zero (f : Hom s t) : f.map 0 = 0 := by sorry
theorem neg (f : Hom s t) (a : B) (ha : s.val a) : f.map (-a) = -f.map a := by sorry
def image (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) : Point B :=
  ⟨fun b => ∃ a, u.val a ∧ f.map a = b, by
    constructor
    · exact ⟨0, u.property.zero, f.zero⟩
    · rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a+b, u.property.plus ha hb, f.plus _ _ (le _ ha) (le _ hb)⟩
    · rintro x ⟨a, ha, rfl⟩
      exact ⟨-a, u.property.neg ha, f.neg a (le _ ha)⟩⟩
theorem image_le (f : Hom s t) (u : Point B) (le : ∀ a, u.val a → s.val a) : ∀ a, (f.image u le).val a → t.val a := by sorry
end Hom
namespace Iso
def identity (s : Point B) : Iso s s := ⟨.identity s, .identity s, fun _ _ => rfl, fun _ _ => rfl⟩
def symm (e : Iso s t) : Iso t s := ⟨e.g, e.f, e.right, e.left⟩
def trans (e : Iso s t) (r : Iso t u) : Iso s u where
  f := e.f.thenMap r.f
  g := r.g.thenMap e.g
  left a ha := by
    change e.g.map (r.g.map (r.f.map (e.f.map a))) = a
    rw [r.left _ (e.f.mem a ha), e.left a ha]
  right a ha := by
    change r.f.map (e.f.map (e.g.map (r.g.map a))) = a
    rw [e.right _ (r.g.mem a ha), r.right a ha]
def restrict (e : Iso s t) (u : Point B) (le : ∀ a, u.val a → s.val a) :
    Iso u (e.f.image u le) where
  f := ⟨e.f.map, fun a ha => ⟨a, ha, rfl⟩, fun a b ha hb => e.f.plus a b (le _ ha) (le _ hb)⟩
  g := ⟨e.g.map, by
    rintro _ ⟨a, ha, rfl⟩
    rwa [e.left _ (le _ ha)],
    fun a b ha hb => e.g.plus a b (e.f.image_le u le _ ha) (e.f.image_le u le _ hb)⟩
  left a ha := e.left _ (le _ ha)
  right a ha := e.right _ (e.f.image_le u le _ ha)
theorem inverse_image (e : Iso s t) (u : Point B) (le : ∀ a, u.val a → s.val a) : e.g.image (e.f.image u le) (e.f.image_le u le) = u := by sorry
theorem order_eq (e : Iso s t) (d : Domain B) : d.sum (ind s.val) = d.sum (ind t.val) := by sorry
end Iso
noncomputable def points (d : Domain B) : Domain (Point B) := restrict (predicates d) Base
noncomputable def spaces (d : Domain B) (s : Point B) : Domain (Space s) := quotientDomain d s.property.congruence
theorem lagrange (d : Domain B) (s : Point B) (r : Domain (Space s)) : d.card = d.sum (ind s.val) * r.card := by sorry
theorem order_positive (d : Domain B) (s : Point B) : 0 < d.sum (ind s.val) := by sorry
theorem order_strict (d : Domain B) (s t : Point B) (le : ∀ a, s.val a → t.val a) (ne : s ≠ t) : d.sum (ind s.val) < d.sum (ind t.val) := by sorry
def isomorphism (B : Type) [IntModule B] : Setoid (Point B) where
  r s t := Nonempty (Iso s t)
  iseqv :=
    ⟨fun s => ⟨Iso.identity s⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨r⟩ => ⟨e.trans r⟩⟩
abbrev Shape (B : Type) [IntModule B] := Quotient (isomorphism B)
def tag (s : Point B) : Shape B := Quotient.mk _ s
theorem tag_iff (s t : Point B) : tag s = tag t ↔ Nonempty (Iso s t) := by sorry
noncomputable def rep (r : Shape B) : Point B := Classical.choose (Quotient.exists_rep r)
theorem rep_tag (r : Shape B) : tag (rep r) = r := by sorry
noncomputable def order (d : Domain B) : Shape B → Nat := Quotient.lift (s := isomorphism B) (fun s => d.sum (ind s.val)) (fun _ _ ⟨e⟩ => e.order_eq d)
theorem order_tag (d : Domain B) (s : Point B) : order d (tag s) = d.sum (ind s.val) := by sorry
noncomputable def index (d : Domain B) (r : Shape B) := d.card / order d r
theorem index_tag (d : Domain B) (s : Point B) : index d (tag s) = (spaces d s).card := by sorry
noncomputable def below (s t : Point B) : Bool := decide (∀ a, s.val a → t.val a)
theorem below_iff (s t : Point B) : below s t = true ↔ ∀ a, s.val a → t.val a := by sorry
theorem index_divides (d : Domain B) (s t : Point B) (le : below s t = true) : index d (tag t) ∣ index d (tag s) := by sorry
def mapsTo (e : Iso s t) (r : Shape B) (u v : Point B) : Prop := tag u = r ∧ ∃ h : ∀ a, u.val a → s.val a, e.f.image u h = v
theorem homogeneous (ps : Domain (Point B)) (s t : Point B) (ht : tag s = tag t) (r : Shape B) : ps.count tag (fun u => below u s) r = ps.count tag (fun u => below u t) r := by sorry
def top (B : Type) [IntModule B] : Point B := ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩
def join (s t : Point B) : Point B := ⟨SumMem s.val t.val, s.property.join t.property⟩
noncomputable def model (d : Domain B) : Model (Point B) (Shape B) where
  points := points d
  shapes := quotientDomain (points d) (isomorphism B)
  tag := tag
  rep := rep
  rep_tag := rep_tag
  below := below
  top := top B
  below_top s := (below_iff _ _).mpr fun _ _ => trivial
  refl s := (below_iff _ _).mpr fun _ h => h
  join := join
  join_le s t u := by
    rw [below_iff, below_iff, below_iff]
    exact s.property.join_le_iff t.property u.property
  order := order d
  strict s t h := order_strict d s t ((below_iff _ _).mp h)
  homogeneous := homogeneous (points d)
  index := index d
  positive := by
    intro r
    obtain ⟨s, rfl⟩ := Quotient.exists_rep r
    exact (index_tag d s).symm ▸ positive (spaces d s) 0
  divides := index_divides d
noncomputable def presentation (d : Domain B) : Presentation (model d) where
  carrier := d
  spaces := spaces d
  below := below_iff
  order := order_tag d
  index s := (index_tag d s).symm
variable {A : Type} [IntModule A] {z : A}
noncomputable def allInternal (d : Domain A) := restrict (points d) (fun _ => True)
noncomputable def cyclicInternal (d : Domain A) (z : A) := restrict (points d) (fun s => Cyclic z (inner s.val))
noncomputable def baseQuotient (d : Domain A) (hz : z + z = 0) : Domain (squareSpan_base hz).Factor := quotientDomain d (squareSpan_base hz).congruence
theorem finite_all (d : Domain A) (hz : z + z = 0) :
    let b := baseQuotient d hz
    let m := model b
    let a := (allInternal d).card
    let e := Presentation.E m
    let f := combined (inside (allInternal d)) ((presentation b).outside (canonical hz))
    f (fun _ => 1) = a + e ∧
    pairs z f = a^2 + 2 * a * e + m.shapes.sum (fun t => m.F t / m.index t * m.chainFactor t) := by sorry
theorem finite_cyclic (d : Domain A) (hz : z + z = 0) :
    let b := baseQuotient d hz
    let c := (cyclicInternal d z).card
    let f := combined (inside (cyclicInternal d z)) (cyclicExt (canonical hz) b)
    f (fun _ => 1) = c + b.card ∧
    pairs z f = c^2 + 2 * c * b.card + b.card * b.sum Model.doubleZero := by sorry
instance prodModule [IntModule X] [IntModule Y] : IntModule (X × Y) where
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  sub a b := (a.1 - b.1, a.2 - b.2)
  nsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  zsmul := ⟨fun n a => (n • a.1, n • a.2)⟩
  add_zero _ := Prod.ext (AddCommMonoid.add_zero _) (AddCommMonoid.add_zero _)
  add_comm _ _ := Prod.ext (AddCommMonoid.add_comm _ _) (AddCommMonoid.add_comm _ _)
  add_assoc _ _ _ := Prod.ext (AddCommMonoid.add_assoc _ _ _) (AddCommMonoid.add_assoc _ _ _)
  neg_add_cancel _ := Prod.ext (AddCommGroup.neg_add_cancel _) (AddCommGroup.neg_add_cancel _)
  sub_eq_add_neg _ _ := Prod.ext (AddCommGroup.sub_eq_add_neg _ _) (AddCommGroup.sub_eq_add_neg _ _)
  zero_zsmul _ := Prod.ext (IntModule.zero_zsmul _) (IntModule.zero_zsmul _)
  one_zsmul _ := Prod.ext (IntModule.one_zsmul _) (IntModule.one_zsmul _)
  add_zsmul _ _ _ := Prod.ext (IntModule.add_zsmul _ _ _) (IntModule.add_zsmul _ _ _)
  zsmul_natCast_eq_nsmul _ _ := Prod.ext (IntModule.zsmul_natCast_eq_nsmul _ _)
    (IntModule.zsmul_natCast_eq_nsmul _ _)
instance piModule {ι : Type} {W : ι → Type} [∀ i, IntModule (W i)] :
    IntModule (∀ i, W i) where
  zero _ := 0
  add a b i := a i + b i
  neg a i := -a i
  sub a b i := a i - b i
  nsmul := ⟨fun n a i => n • a i⟩
  zsmul := ⟨fun n a i => n • a i⟩
  add_zero _ := funext fun _ => AddCommMonoid.add_zero _
  add_comm _ _ := funext fun _ => AddCommMonoid.add_comm _ _
  add_assoc _ _ _ := funext fun _ => AddCommMonoid.add_assoc _ _ _
  neg_add_cancel _ := funext fun _ => AddCommGroup.neg_add_cancel _
  sub_eq_add_neg _ _ := funext fun _ => AddCommGroup.sub_eq_add_neg _ _
  zero_zsmul _ := funext fun _ => IntModule.zero_zsmul _
  one_zsmul _ := funext fun _ => IntModule.one_zsmul _
  add_zsmul _ _ _ := funext fun _ => IntModule.add_zsmul _ _ _
  zsmul_natCast_eq_nsmul _ _ := funext fun _ => IntModule.zsmul_natCast_eq_nsmul _ _
def cyclicDomain (n : Nat) : Domain (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
theorem card_eq_length (d : Domain X) : d.card = d.items.length := by sorry
theorem cyclic_card (n : Nat) : (cyclicDomain n).card = n := by sorry
noncomputable def prodDomain (d : Domain X) (e : Domain Y) : Domain (X × Y) :=
  enumerate (d.items.flatMap (fun x => e.items.map (fun y => (x,y)))) (by
    rintro ⟨x, y⟩
    exact List.mem_flatMap.mpr ⟨x, d.complete _, List.mem_map.mpr ⟨y, e.complete _, rfl⟩⟩)
theorem product_sum (d : Domain X) (e : Domain Y) (a : Domain (X × Y)) (f : X × Y → Nat) : a.sum f = d.sum fun x => e.sum fun y => f (x,y) := by sorry
theorem product_card (d : Domain X) (e : Domain Y) (a : Domain (X × Y)) : a.card = d.card * e.card := by sorry
theorem fin_smul (n : Nat) [NeZero n] (a b : Nat) : a • Fin.ofNat n b = Fin.ofNat n (a*b) := by sorry
theorem fin_one (n : Nat) [NeZero n] (a : Nat) : a • (1 : Fin n) = Fin.ofNat n a := by sorry
theorem fin_zero_iff (n : Nat) [NeZero n] (a : Nat) : Fin.ofNat n a = 0 ↔ n ∣ a := by sorry
theorem period_reduce {n : Nat} {a : A} (h : n • a = 0) (k : Nat) : (k % n) • a = k • a := by sorry
theorem finite_add {n : Nat} [NeZero n] {a : A} (h : n • a = 0) (x y : Fin n) : (x+y).val • a = x.val • a + y.val • a := by sorry
variable {k : Nat} [NeZero k]
def half (k : Nat) [NeZero k] : Fin (2*k) := Fin.ofNat (2*k) k
theorem half_val (k : Nat) [NeZero k] : (half k).val = k := by sorry
theorem half_nonzero (k : Nat) [NeZero k] : half k ≠ 0 := by sorry
theorem half_double (k : Nat) [NeZero k] : half k + half k = 0 := by sorry
theorem two_remainders {j : Nat} (hj : j < 2*k) : k ∣ j ↔ j = 0 ∨ j = k := by sorry
theorem half_cases (x : Fin (2*k)) : x+x = 0 ↔ x = 0 ∨ x = half k := by sorry
omit [NeZero k] in
theorem scalar_half {a : A} (h : a+a=0) {b : A} (he : k • b = a) : (2*k) • b = 0 := by sorry
def shear (k : Nat) [NeZero k] (b : A) (x : A × Fin (2*k)) : A × Fin (2*k) := (x.1 - x.2.val • b, x.2)
theorem shear_bijective (b : A) : Function.Injective (shear k b) ∧ Function.Surjective (shear k b) := by sorry
theorem shear_add {b : A} (h : (2*k) • b = 0) (x y : A × Fin (2*k)) : shear k b (x+y) = shear k b x + shear k b y := by sorry
theorem shear_square {a b : A} (he : k • b = a) : shear k b (a, half k) = (0, half k) := by sorry
def halve (a : Fin (2*k)) := Fin.ofNat k a.val
theorem halve_zero (a : Fin (2*k)) : halve a = 0 ↔ a = 0 ∨ a = half k := by sorry
theorem halve_add (a b : Fin (2*k)) : halve (a+b) = halve a + halve b := by sorry
theorem halve_onto (a : Fin k) : ∃ b : Fin (2*k), halve b = a := by sorry
def reduced {a b : A} (h : a+a=0) (he : k • b = a) :
    Projection (a, half k) (A × Fin k) where
  map x := (x.1 - x.2.val • b, halve x.2)
  plus x y := Prod.ext (congrArg (@Prod.fst A (Fin (2*k))) (shear_add (scalar_half h he) x y))
    (halve_add x.2 y.2)
  surj := by
    rintro ⟨x, j⟩
    obtain ⟨i, rfl⟩ := halve_onto j
    exact ⟨(x + i.val • b, i), Prod.ext AddCommGroup.add_sub_cancel rfl⟩
  kernel := by
    rintro ⟨x, j⟩
    change (x - j.val • b, halve j) = (0,0) ↔
      (x, j) = (0,0) ∨ (x, j) = (a, half k)
    simp only [Prod.mk.injEq, halve_zero, AddCommGroup.sub_eq_zero_iff]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · exact .inl ⟨by rw [hx, Fin.val_zero, NatModule.zero_nsmul], rfl⟩
      · exact .inr ⟨by rw [hx, half_val, he], rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by rw [Fin.val_zero, NatModule.zero_nsmul], .inl rfl⟩
      · exact ⟨by rw [half_val, he], .inr rfl⟩
omit [NeZero k] in
theorem supports_root {m : Nat} [NeZero m] (x : Fin (2*m)) (hx : x+x = 0) (h : x ≠ 0 → k ∣ m) : ∃ b, k • b = x := by sorry
theorem shortest_root {ι : Type} (e : ι → Nat) (j : Nat) (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) : ∃ b, (2^j) • b = x := by sorry
noncomputable def shortest {ι : Type} (e : ι → Nat) (j : Nat) (x : ∀ i, Fin (2*2^(e i))) (hx : x+x=0) (hs : ∀ i, x i ≠ 0 → j ≤ e i) (R : Type) [IntModule R] : Projection (((0 : R), x), half (2^j)) ((R × (∀ i, Fin (2*2^(e i)))) × Fin (2^j)) := reduced (Prod.ext (AddCommMonoid.zero_add _) hx) (b := ((0 : R), Classical.choose (shortest_root e j x hx hs))) (Prod.ext (NatModule.nsmul_zero _) (Classical.choose_spec (shortest_root e j x hx hs)))
namespace TwoFactors
def long (k : Nat) [NeZero k] :
    Projection ((0 : Fin 2), half k) (Fin 2 × Fin k) where
  map x := (x.1, halve x.2)
  surj := by
    rintro ⟨u, v⟩
    obtain ⟨w, hw⟩ := halve_onto v
    exact ⟨(u,w), Prod.ext rfl hw⟩
  plus x y := Prod.ext rfl (halve_add x.2 y.2)
  kernel := by
    rintro ⟨x, j⟩
    change (x, halve j) = (0,0) ↔ (x,j) = (0,0) ∨ (x,j) = (0,half k)
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, halve_zero]
    exact and_or_left
theorem bit (u : Fin 2) : u = 0 ∨ u = 1 := by sorry
def short (a : A) (h : a+a=0) : Projection ((1 : Fin 2),a) A where
  map x := x.2 - x.1.val • a
  surj x := ⟨(0,x), by
    change x - (0 : Fin 2).val • a = x
    rw [Fin.val_zero, NatModule.zero_nsmul]
    grind -abstractProof⟩
  plus := by
    rintro ⟨x, u⟩ ⟨y, v⟩
    have hh : 2 • a = 0 := by rw [NatModule.add_one_nsmul, NatModule.one_nsmul, h]
    change u + v - (x+y).val • a = (u - x.val • a) + (v - y.val • a)
    rw [finite_add hh]
    grind -abstractProof
  kernel := by
    rintro ⟨x, u⟩
    change u - x.val • a = 0 ↔ (x,u) = (0,0) ∨ (x,u) = (1,a)
    rcases bit x with rfl | rfl
    · simp [AddCommGroup.sub_eq_zero_iff, NatModule.zero_nsmul]
    · simp [AddCommGroup.sub_eq_zero_iff, NatModule.one_nsmul]
theorem three_squares (z : Fin 2 × Fin (2*k)) (hz : z+z=0) (hn : z ≠ 0) : z = (0, half k) ∨ z = (1,0) ∨ z = (1,half k) := by sorry
theorem long_even (h : 2 ∣ k) : ∃ x : Fin 2 × Fin (2*k), x+x=(0,half k) := by sorry
theorem short_not_even (a : A) (x : Fin 2 × A) : x+x ≠ (1,a) := by sorry
theorem different_orbits (h : 2 ∣ k) (f : (Fin 2 × Fin (2*k)) → Fin 2 × Fin (2*k)) (hf : ∀ a b, f (a+b) = f a + f b) (u : Fin (2*k)) : f (0, half k) ≠ (1,u) := by sorry
def toggle (a : A) (x : Fin 2 × A) : Fin 2 × A := (x.1, x.2 - x.1.val • a)
theorem toggle_iso (a : A) (h : a+a=0) : Function.Injective (toggle a) ∧ Function.Surjective (toggle a) ∧ (∀ x y, toggle a (x+y) = toggle a x + toggle a y) ∧ toggle a (1,a) = (1,0) := by sorry
def ab (k : Nat) [NeZero k] : Fin 2 × Fin (2*k) := (1,1)
def diag (k : Nat) [NeZero k] (i : Nat) : Fin 2 × Fin k := (Fin.ofNat 2 i, Fin.ofNat k i)
theorem ab_image (k : Nat) [NeZero k] (i : Nat) : (long k).map (i • ab k) = diag k i := by sorry
theorem ab_half (h : 2 ∣ k) : k • ab k = (0,half k) := by sorry
theorem ab_order (h : 2 ∣ k) (i : Nat) : (long k).map (i • ab k) = 0 ↔ k ∣ i := by sorry
theorem ab_labels (h : 2 ∣ k) (i j : Nat) : generated ((0 : Fin 2), half k) (i • ab k, true) = generated ((0 : Fin 2), half k) (j • ab k, true) ↔ i % k = j % k := by sorry
theorem repeated (h : 2 ∣ k) (j : Fin k) (i : Fin (2*k)) : generated ((0 : Fin 2), half k) (i.val • ab k, true) = generated ((0 : Fin 2), half k) (j.val • ab k, true) ↔ i.val = j.val ∨ i.val = j.val + k := by sorry
theorem omitted (h : 2 ∣ k) (j : Fin k) (u : Fin 2) (hu : u ≠ Fin.ofNat 2 j.val) (i : Nat) : (long k).point (u,j) ≠ generated ((0 : Fin 2), half k) (i • ab k, true) := by sorry
end TwoFactors
end Dicyclic.Types
end
section -- PSOS
namespace Dicyclic.PSOS
def rows (n d a : Nat) : Prop := a ∣ 4*n ∧ a ∣ 4*n ∧ n/d*a ∣ 4*n
def allRows (n : Nat) (a : Nat → Nat) : Prop := ∀ d, d ∣ n → rows n d (a d)
def lines (p : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => 1 + p * lines p r
def passes (order : Nat) (count : Nat → Nat) := ∀ q, 0 < count q → count q ∣ order
structure Histogram (n : Nat) (a count : Nat → Nat) : Prop where
  positive : ∀ d, d ∣ n → 0 < a d
  row₁ : ∀ d, d ∣ n → count d = a d
  row₂ : ∀ d, d ∣ n → count (2*d) = a d
  row₄ : ∀ d, d ∣ n → count (4*d) = n/d*a d
  support : ∀ q, 0 < count q → ∃ d, d ∣ n ∧ (q = d ∨ q = 2*d ∨ q = 4*d)
variable {n : Nat} {a count : Nat → Nat}
end Dicyclic.PSOS
end
section -- OrderTypes
namespace Dicyclic.OrderTypes
open Lean.Grind Dicyclic.Counts Dicyclic.Inversion Dicyclic.Inversion.Lattice
open Dicyclic.Types Dicyclic.PSOS
open scoped Classical
noncomputable section
variable {X Y : Type}
def sz (d : Domain X) (p : X → Prop) : Nat := d.sum (ind p)
theorem sz_pos {d : Domain X} {p : X → Prop} (x : X) (h : p x) : 0 < sz d p := by sorry
theorem sz_full (d : Domain X) : sz d (fun _ => True) = d.card := by sorry
theorem sz_one (d : Domain X) (x : X) : sz d (fun y => y = x) = 1 := by sorry
theorem sz_mono {d : Domain X} {p q : X → Prop} (h : ∀ x, p x → q x) : sz d p ≤ sz d q := by sorry
theorem eq_of_incl {d : Domain X} {p q : X → Prop} (h : ∀ x, p x → q x) (e : sz d p = sz d q) : p = q := by sorry
theorem sz_iff {d : Domain X} {p : X → Prop} : 0 < sz d p ↔ ∃ x, p x := by sorry
theorem sz_union {d : Domain X} {p q : X → Prop} (h : ∀ x, p x → ¬ q x) : sz d (fun x => p x ∨ q x) = sz d p + sz d q := by sorry
theorem sz_unique {d : Domain X} {p : X → Prop} (x : X) (hx : p x) (hu : ∀ y, p y → y = x) : sz d p = 1 := by sorry
theorem sum_fibers (d : Domain X) (e : Domain Y) (f : X → Y) (p : X → Prop) (w : Y → Nat) (hw : ∀ y, sz d (fun x => p x ∧ f x = y) = w y) : sz d p = e.sum w := by sorry
theorem uniform_fibers (d : Domain X) (e : Domain Y) (f : X → Y) (p : X → Prop) (q : Y → Prop) (k : Nat) (image : ∀ x, p x → q (f x)) (hw : ∀ y, q y → sz d (fun x => p x ∧ f x = y) = k) : sz d p = k * sz e q := by sorry
theorem match_sel (d : Domain X) (e : Domain Y) {p : X → Prop} {q : Y → Prop} (rel : X → Y → Prop) (hs : ∀ x y, rel x y → p x ∧ q y) (hl : ∀ x, p x → ∃ y, ∀ z, rel x z ↔ y = z) (hr : ∀ y, q y → ∃ x, ∀ z, rel z y ↔ x = z) : sz d p = sz e q := by sorry
variable {A B : Type} [IntModule A] [IntModule B] {z : A}
def size (D : Domain A) (s : Point A) := sz D s.val
def k (D : Domain A) (q : Nat) := sz (points D) (fun s => size D s = q)
theorem size_pos (D : Domain A) (s : Point A) : 0 < size D s := by sorry
theorem size_dvd (D : Domain A) (s : Point A) : size D s ∣ D.card := by sorry
theorem space_size (D : Domain A) (s : Point A) : (spaces D s).card = D.card / size D s := by sorry
theorem k_dvd {D : Domain A} {q : Nat} (h : 0 < k D q) : q ∣ D.card := by sorry
def doubleDom (D : Domain A) : Domain (A × Bool) :=
  enumerate ((D.items.map (fun x => (x, false))) ++ (D.items.map (fun x => (x, true)))) (by
    rintro ⟨x, b⟩
    cases b <;> simp [D.complete x])
def groups (D : Domain A) (z : A) := restrict (predicates (doubleDom D)) (Sub z)
def order (D : Domain A) (H : A × Bool → Prop) := sz D (fun x => H (x,false)) + sz D (fun x => H (x,true))
def counts (D : Domain A) (z : A) (q : Nat) := sz (groups D z) (fun H => order D H.val = q)
omit [IntModule A] in
theorem order_card (D : Domain A) (H : A × Bool → Prop) : order D H = sz (doubleDom D) H := by sorry
omit [IntModule A] in
theorem group_order (D : Domain A) : (doubleDom D).card = 2 * D.card := by sorry
theorem inner_order (D : Domain A) (s : Point A) : order D (inner s.val) = size D s := by sorry
theorem outer_order (D : Domain A) (s : Point A) (a : A) : order D (outer s.val a) = 2 * size D s := by sorry
theorem proj_fiber (D : Domain A) (p : Projection z B) (hz : z ≠ 0) (b : B) : sz D (fun x => p.map x = b) = 2 := by sorry
theorem pre_card (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (s : B → Prop) : sz D (p.pre s) = 2 * sz E s := by sorry
theorem quotient_card (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) : D.card = 2 * E.card := by sorry
theorem label_order (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (s : Point B) (q : Space s) : order D (p.extLabel s.property q) = 4 * size E s := by sorry
def flag (p : Prop) : Nat := if p then 1 else 0
theorem flag_true {p : Prop} (hp : p) : flag p = 1 := by sorry
theorem flag_false {p : Prop} (hp : ¬p) : flag p = 0 := by sorry
theorem single_flag (D : Domain X) (x : X) (w : X → Nat) : D.sum (fun y => flag (x = y) * w y) = w x := by sorry
theorem zero_all (D : Domain X) {w : X → Nat} (h : ∀ x, w x = 0) : D.sum w = 0 := by sorry
theorem sum_labels {Z : Type} {V : Y → Type} (d : Domain X) (e : Domain Y) (r : ∀ y, Domain (V y)) (g : Domain Z) (f : Sum X (Sigma V) → Z) (hi : Function.Injective f) (hs : Function.Surjective f) (w : Z → Nat) : g.sum w = d.sum (fun x => w (f (.inl x))) + e.sum (fun y => (r y).sum (fun v => w (f (.inr ⟨y,v⟩)))) := by sorry
theorem count_split (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (q : Nat) : counts D z q = k D q + (points E).sum (fun s => E.card / size E s * flag (4 * size E s = q)) := by sorry
theorem count_order (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (q : Nat) : counts D z q = k D q + if 4 ∣ q then E.card / (q/4) * k E (q/4) else 0 := by sorry
theorem sz_inj (d : Domain X) (e : Domain Y) (f : X → Y) (p : X → Prop) (hi : ∀ x y, p x → p y → f x = f y → x = y) : sz d p = sz e (fun y => ∃ x, p x ∧ f x = y) := by sorry
theorem sz_le (d : Domain X) (p : X → Prop) : sz d p ≤ d.card := by sorry
theorem le_of_inj (d : Domain X) (e : Domain Y) (f : X → Y) (hi : Function.Injective f) : d.card ≤ e.card := by sorry
def finDom (n : Nat) : Domain (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
theorem fin_card (n : Nat) : (finDom n).card = n := by sorry
def top (A : Type) [IntModule A] : Point A := ⟨fun _ => True, ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩⟩
def bot (A : Type) [IntModule A] : Point A :=
  ⟨fun x => x = 0, ⟨rfl, by rintro a b rfl rfl; grind -abstractProof, by rintro a rfl; grind -abstractProof⟩⟩
theorem top_size (D : Domain A) : size D (top A) = D.card := by sorry
theorem bot_size (D : Domain A) : size D (bot A) = 1 := by sorry
theorem least {f : Nat → Prop} (a : Nat) (ha : f a) : ∃ m, f m ∧ ∀ n, f n → m ≤ n := by sorry
def IsOrd (x : A) (m : Nat) := 0 < m ∧ ∀ t : Nat, t • x = 0 ↔ m ∣ t
theorem smul_diff {x : A} {i j : Nat} (hij : i ≤ j) (he : i • x = j • x) : (j-i) • x = 0 := by sorry
theorem has_order (D : Domain A) (x : A) : ∃ m : Nat, IsOrd x m := by sorry
variable {x : A} {m : Nat}
theorem IsOrd.kill (h : IsOrd x m) : m • x = 0 := by sorry
theorem IsOrd.residue (h : IsOrd x m) (t : Nat) : (t%m) • x = t • x := by sorry
def cyc (x y : A) := ∃ i : Nat, i • x = y
theorem IsOrd.cyclic (h : IsOrd x m) : Base (cyc x) := by sorry
def cycPt (D : Domain A) (x : A) : Point A := ⟨cyc x, (has_order D x).elim (fun _ h => h.cyclic)⟩
theorem self_cyc (x : A) : cyc x x := by sorry
theorem IsOrd.injective (h : IsOrd x m) {i j : Nat} (hi : i < m) (hj : j < m) (e : i • x = j • x) : i = j := by sorry
theorem IsOrd.card (h : IsOrd x m) (D : Domain A) : sz D (cyc x) = m := by sorry
theorem size_sub {s t : Point A} (D : Domain A) (h : ∀ a, s.val a → t.val a) : size D t = size D s * sz (spaces D s) (fun q => ∃ a, t.val a ∧ s.property.coset a = q) := by sorry
theorem ord_dvd (D : Domain A) (s : Point A) (hx : s.val x) (h : IsOrd x m) : m ∣ size D s := by sorry
theorem killed (D : Domain A) (s : Point A) (hx : s.val x) : size D s • x = 0 := by sorry
theorem all_killed (D : Domain A) (x : A) : D.card • x = 0 := by sorry
theorem IsOrd.nonzero (h : IsOrd x m) (hm : 1 < m) : x ≠ 0 := by sorry
theorem IsOrd.gt_one (h : IsOrd x m) (hx : x ≠ 0) : 1 < m := by sorry
theorem IsOrd.factor (h : IsOrd x m) {a b : Nat} (he : m = a*b) : IsOrd (a • x) b := by sorry
theorem smul_coset (s : Point A) (r : Nat) (x : A) : s.property.coset (r • x) = r • s.property.coset x := by sorry
theorem coset_zero_of_mem (s : Point A) (x : A) (h : s.val x) : s.property.coset x = 0 := by sorry
theorem lifted_kill (s : Point A) (r : Nat) (x : A) : r • s.property.coset x = 0 ↔ s.val (r • x) := by sorry
theorem pull_size (D : Domain A) (s : Point A) (u : Point (Space s)) : sz D (fun x => u.val (s.property.coset x)) = size D s * size (spaces D s) u := by sorry
def pull (s : Point A) (u : Point (Space s)) : Point A := ⟨fun x => u.val (s.property.coset x), ⟨u.property.zero, fun hx hy => u.property.plus hx hy, fun hx => u.property.neg hx⟩⟩
def Prime (p : Nat) := 1 < p ∧ ∀ a, a ∣ p → a = 1 ∨ a = p
theorem prime_factor {n : Nat} (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by sorry
theorem Prime.coprime {p r : Nat} (hp : Prime p) (hr : ¬ p ∣ r) : p.Coprime r := by sorry
theorem prime_two : Prime 2 := by sorry
theorem lt_factor {a b c : Nat} (ha : 1 < a) (hc : 0 < c) (he : c = a*b) : b < c := by sorry
theorem prime_order {p : Nat} (D : Domain A) (hp : Prime p) (hx : x ≠ 0) (hk : p • x = 0) : IsOrd x p := by sorry
theorem cauchy (D : Domain A) {p : Nat} (hp : Prime p) (hd : p ∣ D.card) : ∃ x : A, IsOrd x p := by sorry
theorem k_pos (D : Domain A) {q : Nat} (h : q ∣ D.card) : 0 < k D q := by sorry
theorem zero_coprime {d e : Nat} (D : Domain A) (hd : d • x = 0) (he : e • x = 0) (h : d.Coprime e) : x = 0 := by sorry
theorem unique_hall (D : Domain A) {d l : Nat} (h : D.card = d*l) (hc : d.Coprime l) : k D d = 1 := by sorry
theorem two_part {n : Nat} (hn : 0 < n) : ∃ r l : Nat, n = 2^r*l ∧ ¬ 2 ∣ l := by sorry
theorem even_count (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) {t l : Nat} (he : E.card = 2^(t+1)*l) (hl : ¬ 2 ∣ l) : counts D z (2^(t+2)) = 1 + 2*l*k E (2^t) := by sorry
theorem even_excluded (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (he : 2 ∣ E.card) : ¬ passes (doubleDom D).card (counts D z) := by sorry
theorem smul_sub (i : Nat) (x y : A) : i • (x-y) = i • x - i • y := by sorry
theorem map_smul (p : Projection z B) (i : Nat) (x : A) : p.map (i • x) = i • p.map x := by sorry
theorem square_order (D : Domain A) (hz : z ≠ 0) (hz2 : z+z=0) : IsOrd z 2 := by sorry
def oddPre (E : Domain B) (p : Projection z B) (s : Point B) : Point A :=
  ⟨fun x => s.val (p.map x) ∧ E.card • x = 0, by
    constructor
    · exact ⟨by rw [p.map_zero]; exact s.property.zero,NatModule.nsmul_zero _⟩
    · rintro x y ⟨hx,hx0⟩ ⟨hy,hy0⟩
      rw [p.plus, NatModule.nsmul_add, hx0, hy0, AddCommMonoid.add_zero]
      exact ⟨s.property.plus hx hy,rfl⟩
    · rintro x ⟨hx,hx0⟩
      rw [p.map_neg]
      refine ⟨s.property.neg hx,?_⟩
      have e := NatModule.nsmul_add E.card (-x) x
      rw [AddCommGroup.neg_add_cancel,hx0,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩
def img (p : Projection z B) (s : Point A) : Point B := ⟨_,p.image_base s.property⟩
def prept (p : Projection z B) (s : Point B) : Point A := ⟨_,p.pre_base s.property⟩
omit [IntModule B] in
theorem odd_smul (D : Domain A) (E : Domain B) (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) : E.card • z = z := by sorry
theorem odd_image (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) (s : Point B) : img p (oddPre E p s) = s := by sorry
theorem img_card (D : Domain A) (E : Domain B) (p : Projection z B) (u : Point A) (hu : ¬u.val z) : size D u = size E (img p u) := by sorry
theorem odd_pre_size (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) (s : Point B) : size D (oddPre E p s) = size E s := by sorry
theorem pre_size (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (s : Point B) : size D (prept p s) = 2 * size E s := by sorry
theorem pre_image_eq (p : Projection z B) (s : Point B) : img p (prept p s) = s := by sorry
theorem even_inner (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (ho : ¬ 2 ∣ E.card) (d : Nat) : k D (2*d) = k E d := by sorry
theorem odd_inner (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) {d : Nat} (hd : d ∣ E.card) : k D d = k E d := by sorry
theorem order_divides (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) {q : Nat} (hq : 0 < counts D z q) : (q ∣ 2 * E.card) ∨ (4 ∣ q ∧ q/4 ∣ E.card) := by sorry
theorem histogram (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬ 2 ∣ E.card) : Histogram E.card (k E) (counts D z) := by sorry
theorem reduction (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (hz2 : z+z=0) : passes (doubleDom D).card (counts D z) ↔ (¬ 2 ∣ E.card) ∧ ∀ d, d ∣ E.card → k E d ∣ 4*d := by sorry
def torsion (A : Type) [IntModule A] (q : Nat) : Point A :=
  ⟨fun x => q • x = 0, by
    constructor
    · exact NatModule.nsmul_zero _
    · intro x y hx hy
      rw [NatModule.nsmul_add, hx, hy, AddCommMonoid.add_zero]
    · intro x hx
      have e := NatModule.nsmul_add q (-x) x
      rw [AddCommGroup.neg_add_cancel,hx,AddCommMonoid.add_zero,NatModule.nsmul_zero] at e
      exact e.symm⟩
def tor (D : Domain A) (q : Nat) := size D (torsion A q)
theorem sz_remove (d : Domain X) {p q : X → Prop} (h : ∀ x, q x → p x) : sz d p = sz d q + sz d (fun x => p x ∧ ¬ q x) := by sorry
theorem cyc_eq_of_mem (D : Domain A) (s : Point A) (hx : s.val x) (h : IsOrd x (size D s)) : cycPt D x = s := by sorry
theorem line_count (D : Domain A) {p : Nat} (hp : Prime p) : tor D p = 1 + (p-1) * k D p := by sorry
theorem prime_three : Prime 3 := by sorry
def localTest (D : Domain A) := ∀ d, d ∣ D.card → k D d ∣ 4*d
theorem prime_necessary (D : Domain A) {p : Nat} (h3 : 3 ≤ p) (test : localTest D) (hp : Prime p) (hd : p ∣ D.card) : (k D p = 1 ∧ tor D p = p) ∨ (p = 3 ∧ k D p = 4 ∧ tor D p = 9) := by sorry
theorem ord_nine (D : Domain A) (h : (9:Nat) • x = 0) (hn : (3:Nat) • x ≠ 0) : IsOrd x 9 := by sorry
theorem non_elementary_nine (D : Domain A) (ht : tor D 3 = 9) {s : Point A} (hs : size D s = 9) (hn : s ≠ torsion A 3) : ∃ x, s.val x ∧ (3:Nat) • x ≠ 0 := by sorry
theorem nine_count (D : Domain A) (ht : tor D 3 = 9) : tor D 9 = 9 + 6 * (k D 9 - 1) := by sorry
theorem extract {p n : Nat} (hp : Prime p) (hn : 0 < n) : ∃ t l : Nat, n = p^t*l ∧ ¬p ∣ l := by sorry
theorem IsOrd.coprime_sum {y : A} {n : Nat} (D : Domain A) (hx : IsOrd x m) (hy : IsOrd y n) (hc : m.Coprime n) : IsOrd (x+y) (m*n) := by sorry
theorem power_order {p i : Nat} (D : Domain A) (hp : Prime p) (h : IsOrd (p^i • x) p) : IsOrd x (p^(i+1)) := by sorry
theorem largest (D : Domain A) : ∃ (x : A) (m : Nat), IsOrd x m ∧ ∀ (y : A) (n : Nat), IsOrd y n → n ≤ m := by sorry
theorem maximal_kills (D : Domain A) (hx : IsOrd x m) (maximal : ∀ (y : A) (n : Nat), IsOrd y n → n ≤ m) (y : A) : m • y = 0 := by sorry
def Maximal (x : A) (m : Nat) : Prop := IsOrd x m ∧ ∀ y : A, m • y = 0
theorem exponent (D : Domain A) : ∃ (x : A) (m : Nat), Maximal x m := by sorry
theorem Maximal.quotient_killed (D : Domain A) (h : Maximal x m) (q : Space (cycPt D x)) : m • q = 0 := by sorry
theorem factor_criterion (hx : IsOrd x m) {d a : Nat} (he : m = d*a) (j : Nat) : d • (j • x) = 0 ↔ a ∣ j := by sorry
theorem cyc_torsion (D : Domain A) (hx : IsOrd x m) {d : Nat} (hd : d ∣ m) : sz D (fun y => cyc x y ∧ d • y = 0) = d := by sorry
theorem Maximal.lift (D : Domain A) (h : Maximal x m) {d : Nat} (hd : d ∣ m) (q : Space (cycPt D x)) (hq : d • q = 0) : ∃ y : A, d • y = 0 ∧ (cycPt D x).property.coset y = q := by sorry
def meet (s t : Point A) : Point A := ⟨fun a => s.val a ∧ t.val a, ⟨⟨s.property.zero,t.property.zero⟩,fun a b => ⟨s.property.plus a.1 b.1, t.property.plus a.2 b.2⟩,fun a => ⟨s.property.neg a.1,t.property.neg a.2⟩⟩⟩
def push (s t : Point A) : Point (Space s) :=
  ⟨fun q => ∃ a, t.val a ∧ s.property.coset a = q, by
    constructor
    · exact ⟨0,t.property.zero,rfl⟩
    · rintro q r ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
      exact ⟨a+b,t.property.plus ha hb,rfl⟩
    · rintro q ⟨a,ha,rfl⟩
      exact ⟨-a,t.property.neg ha,rfl⟩⟩
theorem push_size (D : Domain A) (s t : Point A) : size D t = size D (meet s t) * size (spaces D s) (push s t) := by sorry
theorem Maximal.tor_eq (D : Domain A) (h : Maximal x m) {d : Nat} (hd : d ∣ m) : tor D d = d * tor (spaces D (cycPt D x)) d := by sorry
theorem tor_div {r d : Nat} (D : Domain A) (hd : r ∣ d) : tor D r ∣ tor D d := by sorry
theorem nine_bound (D : Domain A) (test : localTest D) (ht : tor D 3 = 9) : tor D 9 ≤ 27 := by sorry
theorem Maximal.prime_factor (D : Domain A) (h : Maximal x m) (ho : tor D 2 = 2) (test : localTest D) {p : Nat} (hp : Prime p) (hd : p ∣ (spaces D (cycPt D x)).card) : p = 3 ∧ 3 ∣ m ∧ tor D 3 = 9 ∧ tor (spaces D (cycPt D x)) 3 = 3 := by sorry
theorem Maximal.index (D : Domain A) (h : Maximal x m) (ho : tor D 2 = 2) (test : localTest D) : (spaces D (cycPt D x)).card = 1 ∨ ((spaces D (cycPt D x)).card = 3 ∧ 3 ∣ m) := by sorry
def cyclicOrIndexThree (D : Domain A) := (∃ x : A, IsOrd x D.card) ∨ ∃ (x : A) (m : Nat), D.card = 3*m ∧ 3 ∣ m ∧ IsOrd x m
theorem necessary (D : Domain A) (ho : tor D 2 = 2) (test : localTest D) : cyclicOrIndexThree D := by sorry
theorem full_cyclic (D : Domain A) (hx : IsOrd x D.card) (a : A) : cyc x a := by sorry
theorem cyclic_count (D : Domain A) (hx : IsOrd x D.card) {d : Nat} (hd : d ∣ D.card) : k D d = 1 := by sorry
theorem size_image_div (D : Domain A) (s t : Point A) : size (spaces D s) (push s t) ∣ (spaces D s).card := by sorry
theorem third_index (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) : (spaces D (cycPt D x)).card = 3 := by sorry
theorem small_torsion (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) : tor D 3 ≤ 9 := by sorry
theorem three_count (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) : k D 3 = 1 ∨ k D 3 = 4 := by sorry
theorem inside_cyclic (D : Domain A) (hx : IsOrd x m) (t : Point A) (hle : ∀ a, t.val a → cyc x a) : t = meet (cycPt D x) (torsion A (size D t)) := by sorry
theorem image_one (D : Domain A) (s t : Point A) (h : size (spaces D s) (push s t) = 1) : ∀ a, t.val a → s.val a := by sorry
theorem prime_to_three (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) {d : Nat} (hd : d ∣ D.card) (h3 : ¬3 ∣ d) : k D d = 1 := by sorry
theorem contains_fixed (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) {r : Nat} {t : Point A} (ht : size D t = 3*r) : ∀ a, (meet (cycPt D x) (torsion A r)).val a → t.val a := by sorry
theorem pull_push (s t : Point A) (h : ∀ a, s.val a → t.val a) : pull s (push s t) = t := by sorry
theorem push_pull (s : Point A) (u : Point (Space s)) : push s (pull s u) = u := by sorry
theorem quotient_count (D : Domain A) (s : Point A) (d : Nat) (hall : ∀ t, size D t = d * size D s → ∀ a, s.val a → t.val a) : k D (d * size D s) = k (spaces D s) d := by sorry
theorem index_three_counts (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) {d : Nat} (hd : d ∣ D.card) : k D d = 1 ∨ k D d = 4 := by sorry
def cyclicModel (A : Type) [IntModule A] (n : Nat) : Prop := ∃ f : Fin n → A, Function.Injective f ∧ Function.Surjective f ∧ ∀ x y : Fin n, f (x+y) = f x + f y
def productModel (A : Type) [IntModule A] (n : Nat) : Prop := ∃ f : Fin 3 × Fin n → A, Function.Injective f ∧ Function.Surjective f ∧ ∀ x y : Fin 3 × Fin n, f (x.1+y.1,x.2+y.2) = f x + f y
theorem onto_of_card (d : Domain X) (e : Domain Y) (f : X → Y) (hi : Function.Injective f) (hc : d.card = e.card) : Function.Surjective f := by sorry
theorem to_cyclic (D : Domain A) (hx : IsOrd x D.card) : cyclicModel A D.card := by sorry
theorem of_cyclic {n : Nat} (hn : 0 < n) (e : cyclicModel A n) : ∃ x : A, IsOrd x n := by sorry
theorem of_product {n : Nat} (hn : 0 < n) (e : productModel A n) : ∃ x : A, IsOrd x n := by sorry
theorem to_product (D : Domain A) (hx : Maximal x m) (hq : (spaces D (cycPt D x)).card = 3) (hd : 3 ∣ m) : productModel A m := by sorry
theorem lift_local (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (hz2 : z+z=0) (ho : ¬2 ∣ E.card) (test : localTest E) : localTest D := by sorry
theorem two_elements (D : Domain A) (E : Domain B) (p : Projection z B) (hz : z ≠ 0) (ho : ¬2 ∣ E.card) : tor D 2 = 2 := by sorry
theorem models_of_test (D : Domain A) {n : Nat} (hn : D.card = 2*n) (two : tor D 2 = 2) (test : localTest D) : cyclicModel A (2*n) ∨ (9 ∣ n ∧ productModel A (2*n/3)) := by sorry
theorem test_of_models (D : Domain A) {n : Nat} (hn : D.card = 2*n) (h : cyclicModel A (2*n) ∨ (9 ∣ n ∧ productModel A (2*n/3))) : ∀ d, d ∣ D.card → k D d = 1 ∨ k D d = 4 := by sorry
theorem classification (D : Domain A) {n : Nat} (hn : D.card = 2*n) (hz : z ≠ 0) (hz2 : z+z=0) : passes (doubleDom D).card (counts D z) ↔ (¬ 2 ∣ n) ∧ (cyclicModel A (2*n) ∨ (9 ∣ n ∧ productModel A (2*n/3))) := by sorry
theorem rank_lines (D : Domain A) {p r : Nat} (hp : Prime p) (h : tor D p = p^r) : k D p = lines p r := by sorry
theorem tor_product (D : Domain A) (E : Domain B) (q : Nat) : tor (prodDomain D E) q = tor D q * tor E q := by sorry
theorem tor_cyclic {n : Nat} [NeZero n] {r : Nat} (hr : r ∣ n) : tor (finDom n) r = r := by sorry
theorem count_thirteen {a b : Nat} [NeZero a] [NeZero b] (ha : 9 ∣ a) (hb : 9 ∣ b) : k (prodDomain (finDom a) (finDom b)) 9 = 13 := by sorry
theorem count_four (D : Domain A) (hx : IsOrd x m) (hc : D.card = 3*m) {y : A} (hy : (3:Nat) • y = 0) (ny : ¬cyc x y) {r : Nat} (hd : 3*r ∣ m) : k D (3*r) = 4 := by sorry
theorem prime_five : Prime 5 := by sorry
theorem example_hundred :
    let E := prodDomain (finDom 5) (finDom 5)
    let D := prodDomain (finDom 2) E
    let z := ((1:Fin 2),(0 : Fin 5 × Fin 5))
    z ≠ 0 ∧ z+z=0 ∧ (doubleDom D).card = 100 ∧ counts D z 5 = 6 ∧
      ¬passes (doubleDom D).card (counts D z) := by sorry
end
end Dicyclic.OrderTypes
end
section -- Flags
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Counts
open scoped Classical
variable {A : Type} [IntModule A]
def W (x : A) := x+x = 0
def dbl (H : A → Prop) (x : A) := ∃ y, H y ∧ y+y = x
def soc (H : A → Prop) (x : A) := H x ∧ W x
def meet (U V : A → Prop) (x : A) := U x ∧ V x
variable {H K U V T : A → Prop}
theorem wbase : Base (@W A _) := by sorry
theorem meet_base (u : Base U) (v : Base V) : Base (meet U V) := by sorry
theorem soc_base (b : Base H) : Base (soc H) := by sorry
theorem dbl_base (b : Base H) : Base (dbl H) := by sorry
theorem flag (four : ∀ x : A, W (x+x)) (b : Base H) (x : A) (hx : dbl H x) : soc H x := by sorry
noncomputable def liftOf (H : A → Prop) (x : A) : A := if h : dbl H x then Classical.choose h else 0
theorem lift_spec {x : A} (h : dbl H x) : H (liftOf H x) ∧ liftOf H x + liftOf H x = x := by sorry
theorem fiber (b : Base H) {x y : A} (h : dbl H x) : H y ∧ y+y=x ↔ soc H (y - liftOf H x) := by sorry
theorem plus_defect (b : Base H) {x y : A} (hx : dbl H x) (hy : dbl H y) : soc H (liftOf H x + liftOf H y - liftOf H (x+y)) := by sorry
def common (H K : A → Prop) := meet (dbl H) (dbl K)
def kernelSum (H K : A → Prop) := SumMem (soc H) (soc K)
noncomputable def diff (H K : A → Prop) (x : A) := liftOf H x - liftOf K x
theorem diff_mem {x : A} (hx : common H K x) : W (diff H K x) := by sorry
theorem diff_add (h : Base H) (k : Base K) {x y : A} (hx : common H K x) (hy : common H K y) : kernelSum H K (diff H K x + diff H K y - diff H K (x+y)) := by sorry
theorem sum_image (h : Base H) (k : Base K) (z : A) : soc (SumMem H K) z ↔ ∃ x, common H K x ∧ kernelSum H K (z - diff H K x) := by sorry
structure LinearOn (S : A → Prop) (f : A → A) : Prop where
  target : ∀ {x}, S x → W (f x)
  plus : ∀ {x y}, S x → S y → f (x+y) = f x + f y
theorem linear_extension (d : Domain A) {S : A → Prop} (s : Base S) (u : Base U) (sub : ∀ x, S x → U x) (wu : ∀ x, U x → W x) (R : A → A → Prop) (add : ∀ {x y a b}, U x → U y → R x a → R y b → R (x+y) (a+b)) (sur : ∀ x, U x → ∃ a, W a ∧ R x a) (f : A → A) (lf : LinearOn S f) (rf : ∀ x, S x → R x (f x)) : ∃ g, LinearOn U g ∧ (∀ x, U x → R x (g x)) ∧ ∀ x, S x → g x = f x := by sorry
structure ModMap (S T : A → Prop) (p : A → A) : Prop where
  mem : ∀ {x}, S x → W (p x)
  add : ∀ {x y}, S x → S y → T (p x + p y - p (x+y))
theorem diff_linear (h : Base H) (k : Base K) : ModMap (common H K) (kernelSum H K) (diff H K) := by sorry
theorem lift_and_extend (d : Domain A) (u : Base U) (t : Base T) (wu : ∀ x, U x → W x) {p : A → A} (hp : ModMap U T p) : ∃ g, LinearOn W g ∧ ∀ x, U x → T (g x - p x) := by sorry
def twist (f : A → A) (x : A) := x + f (x+x)
def move (f : A → A) (H : A → Prop) (x : A) := H (twist f x)
variable {f : A → A}
variable (four : ∀ x : A, W (x+x)) (l : LinearOn W f)
include four l in
theorem twist_double (x : A) : twist f x + twist f x = x+x := by sorry
include four l in
theorem involution (x : A) : twist f (twist f x) = x := by sorry
include four l in
theorem twist_plus (x y : A) : twist f (x+y) = twist f x + twist f y := by sorry
include l in
theorem twist_fix (x : A) (hx : W x) : twist f x = x := by sorry
include four l in
theorem move_base (h : Base H) : Base (move f H) := by sorry
include four l in
theorem move_dbl (H : A → Prop) : dbl (move f H) = dbl H := by sorry
include l in
theorem move_soc (H : A → Prop) : soc (move f H) = soc H := by sorry
def realization (U V H : A → Prop) := Base H ∧ dbl H = U ∧ soc H = V
abbrev Fiber (U V : A → Prop) := { H // realization U V H }
def shift (four : ∀ x : A, W (x+x)) (l : LinearOn W f) (H : Fiber U V) : Fiber U V := ⟨move f H.val,move_base four l H.property.1, (move_dbl four l _).trans H.property.2.1,(move_soc l _).trans H.property.2.2⟩
include four l in
theorem shift_twice (H : Fiber U V) : shift four l (shift four l H) = H := by sorry
include four l in
theorem section_change (H : Fiber U V) {x : A} (hx : U x) : V (liftOf (shift four l H).val x - liftOf H.val x - f x) := by sorry
variable {U' V' : A → Prop}
def realizes (K : Fiber U' V') (p : A → A) (H : Fiber U V) : Prop := ∀ x, meet U U' x → SumMem V V' (diff H.val K.val x - p x)
noncomputable def frequency (hs : Domain (Fiber U V)) (K : Fiber U' V') (p : A → A) := hs.sum (fun H => if realizes K p H then 1 else 0)
theorem sub_map {p q : A → A} (t : Base T) (m : ModMap U T p) (n : ModMap U T q) : ModMap U T (fun x => q x - p x) := by sorry
include four in
theorem uniform_difference (d : Domain A) (hs : Domain (Fiber U V)) (H₀ : Fiber U V) (K : Fiber U' V') {p q : A → A} (m : ModMap (meet U U') (SumMem V V') p) (n : ModMap (meet U U') (SumMem V V') q) : frequency hs K p = frequency hs K q := by sorry
end Dicyclic.Flags
end
section -- FlagCount
namespace Dicyclic.Flags
open Lean.Grind Dicyclic.Inversion Dicyclic.Inversion.Lattice Dicyclic.Counts
open Dicyclic.OrderTypes Dicyclic.Types
open scoped Classical
noncomputable section
variable {A : Type} [IntModule A] {H U V S : A → Prop} {x z : A}
theorem translate_sz (d : Domain A) (H : A → Prop) (a : A) : sz d (fun y => H (y-a)) = sz d H := by sorry
theorem fiber_size (d : Domain A) (h : Base H) (hx : dbl H x) : sz d (fun y => H y ∧ y+y=x) = sz d (soc H) := by sorry
theorem subgroup_size (d : Domain A) (h : Base H) : sz d H = sz d (soc H) * sz d (dbl H) := by sorry
def adjoin (S : A → Prop) (z : A) (x : A) := S x ∨ S (x-z)
theorem adjoin_base (s : Base S) (h : S (z+z)) : Base (adjoin S z) := by sorry
theorem outside (s : Base S) (hz : ¬ S z) (x : A) (hx : S x) : ¬ S (x-z) := by sorry
theorem adjoin_size (d : Domain A) (s : Base S) (hz : ¬ S z) : sz d (adjoin S z) = 2 * sz d S := by sorry
def cut (S H : A → Prop) (x : A) := H x ∧ S (x+x)
theorem cut_flag (s : Base S) (h : realization (adjoin S z) V H) : realization S V (cut S H) := by sorry
theorem adjoin_flag (s : Base S) (hz : ¬ S z) (vz : V z) (e : x+x=z) (h : realization S V H) : realization (adjoin S z) V (adjoin H x) ∧ cut S (adjoin H x) = H := by sorry
theorem recover (_s : Base S) (e : x+x=z) (h : realization (adjoin S z) V H) (hx : H x) : adjoin (cut S H) x = H := by sorry
def lifts (d : Domain A) (U V : A → Prop) := sz (predicates d) (realization U V)
theorem lift_step (d : Domain A) (s : Base S) (hz : ¬ S z) (vz : V z) (ez : ∃ x, x+x=z) : lifts d (adjoin S z) V * sz d V = lifts d S V * sz d W := by sorry
theorem lift_zero (d : Domain A) (v : Base V) (wv : ∀ x, V x → W x) : lifts d (fun x => x=0) V = 1 := by sorry
theorem lift_power (d : Domain A) (u : Base U) (v : Base V) (uv : ∀ x, U x → V x) (wv : ∀ x, V x → W x) (onto : ∀ z : A, W z → ∃ x, x+x=z) : ∃ b : Nat, sz d U = 2^b ∧ lifts d U V * (sz d V)^b = (sz d W)^b := by sorry
theorem lift_card (d : Domain A) (u : Base U) (v : Base V) (uv : ∀ x, U x → V x) (wv : ∀ x, V x → W x) (onto : ∀ z : A, W z → ∃ x, x+x=z) {b c r : Nat} (bU : sz d U = 2^b) (cV : sz d V = 2^c) (rW : sz d W = 2^r) : lifts d U V = 2^(b*(r-c)) := by sorry
omit [IntModule A] in
theorem difference_sz (d : Domain A) (sub : ∀ x, S x → U x) : sz d (fun x => U x ∧ ¬ S x) = sz d U - sz d S := by sorry
def gauss (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => gauss (n-1) k * (2^n-1) / (2^(k+1)-1)
termination_by k => k
def subs (d : Domain A) (S T : A → Prop) (size : Nat) (U : A → Prop) := Base U ∧ (∀ x, S x → U x) ∧ (∀ x, U x → T x) ∧ sz d U = size
theorem subspace_count (d : Domain A) {S T : A → Prop} (s : Base S) (t : Base T) (wt : ∀ x, T x → W x) (st : ∀ x, S x → T x) {n k : Nat} (kn : k ≤ n) (size : sz d T = 2^n * sz d S) : sz (predicates d) (subs d S T (2^k * sz d S)) = gauss n k := by sorry
def classAt (d : Domain A) (E : A → Prop) (b c : Nat) (H : A → Prop) := Base H ∧ (∀ x, E x → H x) ∧ sz d (dbl H) = 2^b ∧ sz d (soc H) = 2^c
theorem sum_over_flags (d : Domain A) {E : A → Prop} (four : ∀ x : A, W (x+x)) (we : ∀ x, E x → W x) (b c : Nat) : sz (predicates d) (classAt d E b c) = (predicates d).sum (fun V => if subs d E W (2^c) V then (predicates d).sum (fun U => if subs d (fun x => x=0) V (2^b) U then lifts d U V else 0) else 0) := by sorry
theorem flag_count (d : Domain A) {E : A → Prop} (e : Base E) (we : ∀ x, E x → W x) (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z) {m r b c : Nat} (me : sz d E = 2^m) (rw' : sz d W = 2^r) (bc : b ≤ c) (mc : m ≤ c) (cr : c ≤ r) : sz (predicates d) (classAt d E b c) = gauss (r-m) (c-m) * gauss c b * 2^(b*(r-c)) := by sorry
theorem cardinal_square (d : Domain A) (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z) : d.card = sz d W * sz d W := by sorry
def weight (d : Domain A) (E : A → Prop) (b c : Nat) := (predicates d).sum (fun H => if classAt d E b c H then d.card / sz d H else 0)
theorem flag_weight (d : Domain A) {E : A → Prop} (e : Base E) (we : ∀ x, E x → W x) (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z) {m r b c : Nat} (me : sz d E = 2^m) (rw' : sz d W = 2^r) (bc : b ≤ c) (mc : m ≤ c) (cr : c ≤ r) : weight d E b c = gauss (r-m) (c-m) * gauss c b * 2^(b*(r-c)+2*r-b-c) := by sorry
def favorable (d : Domain A) (T : A → Prop) := d.sum (fun y => sz d (fun x => T ((x-y)+(x-y))))
theorem double_test (d : Domain A) (four : ∀ x : A, W (x+x)) (onto : ∀ z : A, W z → ∃ x, x+x=z) (T : A → Prop) : favorable d T * sz d W = d.card^2 * sz d (soc T) := by sorry
end
end Dicyclic.Flags
end
