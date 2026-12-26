import ClassicalFPP.SectionSevenSignGroup
import ClassicalFPP.SectionSevenSpinors

/-! Clifford lifts of diagonal signs. A single lift is determined up
to sign. The simultaneous action on two spin factors is a representation. -/

noncomputable section
open scoped Classical TensorProduct
open Module Langlands.RealCoveringGroups ClassicalFPP.SpinClifford
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ClassicalFPP.SectionSeven

variable {c : ℕ} {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

/-- The Clifford relations for the selected unit axes. -/
structure Axes (c : ℕ) (X : Type*) [AddCommGroup X] [Module ℂ X] where
  op : Fin c → End ℂ X
  square : ∀ i, ∀ x, op i (op i x) = -x
  orthogonal : ∀ {i j}, i ≠ j → ∀ x, op i (op j x) = - op j (op i x)

namespace Axes

def ofClifford {I : Type} [Fintype I] (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X)
    (e : Fin c ↪ I) : Axes c X where
  op i := coordinate F (e i)
  square i := coordinate_square_apply F (e i)
  orthogonal h := coordinate_anti F (e.injective.ne h)

open private Langlands.RealCoveringGroups.subsetOrderList
  Langlands.RealCoveringGroups.subsetOrderList_mem
  Langlands.RealCoveringGroups.subsetOrderList_nodup
  from LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordVolumeDegrees

def order (c : ℕ) : List (Fin c) := Langlands.RealCoveringGroups.subsetOrderList Finset.univ

theorem prod_order {G : Type*} [CommMonoid G] (g : Fin c → G) :
    ((order c).map g).prod = ∏ i, g i := by
  have hn : (order c).Nodup := Langlands.RealCoveringGroups.subsetOrderList_nodup (Finset.univ : Finset (Fin c))
  have h : (order c).toFinset = Finset.univ := by
    ext i
    simp [order, Langlands.RealCoveringGroups.subsetOrderList_mem]
  rw [← h, List.prod_toFinset _ hn]

variable (C : Axes c X) (D : Axes c Y)

def step (s : Signs c) (i : Fin c) : End ℂ X := if s.val i = 1 then 1 else C.op i

def lift (s : Signs c) : End ℂ X := ((order c).map (C.step s)).prod

def pair (i : Fin c) : End ℂ (X ⊗[ℂ] Y) := TensorProduct.map (C.op i) (D.op i)

theorem pair_square (i : Fin c) : C.pair D i * C.pair D i = 1 := by
  apply TensorProduct.ext'
  intro x y
  simp [pair, C.square, D.square, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

theorem pair_commute (i j : Fin c) : Commute (C.pair D i) (C.pair D j) := by
  by_cases h : i = j
  · exact h ▸ Commute.refl _
  apply TensorProduct.ext'
  intro x y
  simp [pair, C.orthogonal h, D.orthogonal h, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

def diagonal (s : Signs c) (i : Fin c) : End ℂ (X ⊗[ℂ] Y) :=
  if s.val i = 1 then 1 else C.pair D i

theorem diagonal_mul (s t : Signs c) (i : Fin c) :
    C.diagonal D (s * t) i = C.diagonal D s i * C.diagonal D t i := by
  have h : (-1 : ℤˣ) ≠ 1 := by
    intro he
    exact absurd (congrArg Units.val he) (by norm_num)
  rcases Int.units_eq_one_or (s.val i) with hs | hs <;>
    rcases Int.units_eq_one_or (t.val i) with ht | ht <;>
    simp [diagonal, hs, ht, h, C.pair_square]

theorem product_mul (s t : Signs c) (l : List (Fin c)) :
    (l.map (C.diagonal D (s*t))).prod =
    (l.map (C.diagonal D s)).prod * (l.map (C.diagonal D t)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hc : Commute (C.diagonal D t i) (l.map (C.diagonal D s)).prod := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      unfold diagonal
      split_ifs <;> first | exact Commute.one_left _ | exact Commute.one_right _ |
        exact C.pair_commute D _ _
    simp only [List.map_cons, List.prod_cons, C.diagonal_mul, ih, mul_assoc]
    rw [← mul_assoc (C.diagonal D t i), hc.eq, mul_assoc]

theorem product_pure (s : Signs c) (l : List (Fin c)) (x : X) (y : Y) :
    (l.map (C.diagonal D s)).prod (x ⊗ₜ[ℂ] y) =
      ((l.map (C.step s)).prod x) ⊗ₜ[ℂ] ((l.map (D.step s)).prod y) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, End.mul_apply, ih, diagonal, step]
    split <;> simp [pair]

/-- Cancellation of the Clifford signs in the diagonal quotient. -/
def simultaneous : Representation ℂ (Signs c) (X ⊗[ℂ] Y) where
  toFun s := ((order c).map (C.diagonal D s)).prod
  map_one' := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact if_pos (show (1 : Signs c).val i = 1 from rfl)
  map_mul' s t := C.product_mul D s t _

theorem simultaneous_pure (s : Signs c) (x : X) (y : Y) :
    C.simultaneous D s (x ⊗ₜ[ℂ] y) = C.lift s x ⊗ₜ[ℂ] D.lift s y :=
  C.product_pure D s _ x y

end Axes
end ClassicalFPP.SectionSeven
