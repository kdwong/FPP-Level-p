import AlgebraicFPP.SpinChamberOperators
import AlgebraicFPP.SpinCentralRestriction

/-! Factorization of the ordered positive image on the selected compact space. -/

noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 2300

namespace ClassicalFPP.SectionSeven.SignedOrder
open ClassicalFPP.SectionFour

variable {c : ℕ}
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

open Representation Module
open Axes Langlands.LinearAlgebraicGroups Langlands.RealCoveringGroups
  ClassicalFPP.CompactFactor ClassicalFPP.RationalComodule
variable {d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (U : SpinPlanes (c+d) c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (τ : CompactType A)
variable {K F J M N : Type} [Group K] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup J] [Module ℂ J] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N]

/-- The ordered positive image, together with the coordinates of
the induced map on the indicated multiplicity space. -/
structure OrderedImage (δ : Representation ℂ K F) (η : Representation ℂ K J)
    (L : M →ₗ[ℂ] N) where
  V : Type
  [addV : AddCommGroup V]
  [spaceV : Module ℂ V]
  W : Type
  [addW : AddCommGroup W]
  [spaceW : Module ℂ W]
  ρ : Representation ℂ K V
  σ : Representation ℂ K W
  [semisimple : IsSemisimpleRepresentation ρ]
  op : ρ.IntertwiningMap σ
  image : op.range.toRepresentation.Equiv η
  source : δ.IntertwiningMap ρ ≃ₗ[ℂ] M
  target : δ.IntertwiningMap σ ≃ₗ[ℂ] N
  commute : target.toLinearMap.comp (IntertwiningMap.llcomp δ ρ σ op) =
    L.comp source.toLinearMap

attribute [instance] OrderedImage.addV OrderedImage.spaceV OrderedImage.addW
  OrderedImage.spaceW OrderedImage.semisimple

def OrderedImage.factor {δ : Representation ℂ K F} {η : Representation ℂ K J}
    {L : M →ₗ[ℂ] N} (E : OrderedImage δ η L)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] (B : M →ₗ[ℂ] Y)
    (C : Y →ₗ[ℂ] N) (h : L = C.comp B)
    {Φ : Branches} (hc : Factors Φ C) :
    LongOperator δ η B Φ (fun _ _ ↦ False) where
  V := E.V
  W := E.W
  L := N
  ρ := E.ρ
  σ := E.σ
  A := E.op
  image := E.image
  R := E.source.toLinearMap
  R' := E.source.symm.toLinearMap
  source := .equiv E.source
  S := E.target.toLinearMap
  S' := E.target.symm.toLinearMap
  target := .equiv E.target
  C := C
  complementary := hc
  factorization := E.commute.trans (congrArg (fun f : M →ₗ[ℂ] N ↦ f.comp E.source.toLinearMap) h)

variable {a : Grade c} {Y : Ray → Type} [∀ t, AddCommGroup (Y t)] [∀ t, Module ℂ (Y t)]

/-- Meromorphic continuation is required only for a family in which
all parameters of crossed roots are constant. -/
def ConstantCrossings (T : Operators (line x I)) : Prop :=
  ∀ b u (h : ∀ t, Forward (line x I t) b u),
    (∀ p q, Crosses b u p q → ∀ v v' : ℝ,
      w (move I x v) q - w (move I x v) p =
        w (move I x v') q - w (move I x v') p) →
    Nonempty (CrossedIntegral x (slope I) b u (fun t ↦ T.operator t b u (h t)))

theorem intertwiners_of_walls (δ : Representation ℂ K F)
    (η : ∀ t, Representation ℂ K (Y t))
    (T : Operators (line x I)) (hw : OnWalls U τ T) (hconst : ConstantCrossings T)
    (hs : Refines a x I) (p : T.W a →ₗ[ℂ] T.W a)
    (him : ∀ t, Nonempty (OrderedImage δ (η t)
      ((T.operator t a (opposite a) (hs.forward t.val t.property _)).comp p))) :
    Nonempty (Intertwiners x I δ η (ProjectedLineFactor U τ d x I) (fun _ _ _ ↦ False)) := by
  obtain ⟨b,hb,ha⟩ := hs.cut
  have h₁ (t : Ray) : Forward (line x I t) a b := hs.forward _ t.property b
  have h₂ (t : Ray) : Forward (line x I t) b (opposite a) := ha.forward hs _ t.property
  obtain ⟨L⟩ := hconst a b h₁ (fun p q hpq v v' ↦ fixed_crossed_parameters hb x v v' p q hpq)
  refine ⟨{ source := T.W a
            middle := T.W b
            B := fun t ↦ (T.operator t a b (h₁ t)).comp p
            internal := (L.centralIntegral hb).precomp p
            operator := fun t ↦ ?_ }⟩
  refine (Classical.choice (him t)).factor ((T.operator t a b (h₁ t)).comp p)
    (T.operator t b (opposite a) (h₂ t)) ?_ (OnWalls.complementary U τ hw hs t b ha)
  exact congrArg (fun L : T.W a →ₗ[ℂ] T.W (opposite a) ↦ L.comp p)
    (T.cocycle t a b (opposite a) (h₁ t) (h₂ t) (hs.forward _ t.property _))

end ClassicalFPP.SectionSeven.SignedOrder
