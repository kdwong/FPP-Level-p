import SharedGK.Modules.Basic
import AlgebraicFPP.PrincipalImageOnFace
import AlgebraicFPP.PrincipalWalls
import AlgebraicFPP.SelectedSpinCircles

/-! Selection on a fixed summand at the interior Levi. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]

namespace SplitMatrices
variable (F : SplitMatrices P r J)

local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)
variable [ρP : P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
  {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]
  {U : Type} [AddCommGroup U] [Module ℂ U]
  {a b : Grade r} {m : ℕ} {l : Fin r → ℕ} {x : Fin r → ℝ} {h : ℝ}
  {D : PlaneFlags P M U r} {ν ξ : Dual ℂ U}

variable {I : Finset (Fin r)} {k : ℂ}
local notation "par" => SignedOrder.line x I
local notation "z₀" => interiorParameter x I


namespace Grouped
open Representations SectionSeven.Orientation
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

open CompactFactor SectionSeven.Axes Langlands.LinearAlgebraicGroups Langlands.HarishChandra
variable {F} [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    {G₁ : PlaneFlags P M (Fin r → ℂ) r}
    {Z : Representations.{0} M}
    {d : ℕ} (U₀ : SpinPlanes (r+d) r → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (K : ABPTV.CompactRealization A) (C₀ : CartanEquivariant P)
    (E : CompactWeightData P) {μ : CompactType A} {allowed : CompactType A → Prop}
    {y : Fin r → ℝ} (hm : LineMotion d x I) (hy : ∀ i, 0 < y i) (hi : Function.Injective y)
    (ho : ∀ i j, x i < x j → y i < y j)
    (L : F.ClosedIntegrals (G₁.seriesEvaluation Z))

local notation "Ix" => Fin r ⊕ Fin r
local notation "ax" => (Sum.elim id id : Ix → Fin r)
local notation "ν₀" => parameter 1 x
local notation "ξ₀" => parameter 1 (slope I)
local notation "q₀" => initial hy hi
local notation "W₀" => G₁.member Z ν₀ ξ₀
local notation "B₀" => G₁.onLine Z ν₀ ξ₀ L.family
local notation "rt" => ((L.lines x I).restrict zero_lt_one)

variable (T : Grouped F v k G₁ (parameter 1 x) (parameter 1 (slope I)) Q (initial hy hi) x I)
    (hC : MixedFrame.ZeroCommutant (T.innerModule Z))

abbrev longAt (t : Ray) :=
  (B₀).operator t (q₀) (SignedOrder.opposite (q₀))
    ((rt).forward t _ _ ((initial_refines hm hy hi ho).forward _ t.property _))

theorem images
    (H : T.OnFace Z K C₀ E d hC (longAt hm hy hi ho L))
    (hf : FiniteTypeMultiplicities Z.coaction)
    (hl : E.IsLowest (G₁.member Z (parameter 1 x) (parameter 1 (slope I)) origin (initial hy hi)).coaction μ)

    (hd₁ : ∀ τ, allowed τ → LineDecomposition U₀ τ)
    (hd₂ : ∀ τ, allowed τ → EndDecomposition U₀ τ)
    (hr : ∀ (τ : CompactType A) p q, ∃ p' q',
      angularGenerator U₀ τ.action p' q' = -angularGenerator U₀ τ.action p q)
    (hr₀ : L.Rotations U₀)
    (h₀ : d = 0 → ∀ a b : Grade r, Adjacent a b → ∀ i j, Crosses a b i j →
      ax i = ax j → ∀ η, F.ClosedCone η b a)
    {ε δ : ℕ} {X : HC.{0} ρP.pair}
    (hodd : ε = 1 → δ = 1 → d = 0 ∧ r % 2 = 1) :
    (ε = 1 → δ = 1 → OddOpposition (P := P) K x I ε δ X μ (fun t ↦ (W₀) t (q₀))) ∧
    SpinPositiveSeries (P := P) K U₀ x y I μ allowed (fun t ↦ (W₀) t (q₀)) := by
  refine ⟨fun he hd ↦ H.opposition hm (hodd he hd).1 (hodd he hd).2 hf hl,?_⟩
  let V₀ := G₁.variation Z ν₀ ξ₀ hf
  refine selected_series_of_circles (P := P) (x := x) (y := y) (I := I)
    (μ := μ) (allowed := allowed) K U₀ V₀ hm hy hi ho hd₁ hd₂ hr
    (fun _ _ _ e ↦ e) (B₀) (rt).forward (rt).fixed (L.angles U₀ x I hf hr₀ h₀ (rt).forward)
    E hl (T.stage Z hC) (fun V i p hr hi _ ↦ H.positive hm V i p hr hi) ?_
  intro t
  exact ⟨_,𝟙 _,𝟙 _,fun _ _ e ↦ e,fun z ↦ ⟨z,rfl⟩⟩

#print axioms images
end Grouped
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
