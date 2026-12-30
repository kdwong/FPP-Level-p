import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationMultiplicityIndex
import AlgebraicFPP.DeformationSignAtEquality
import AlgebraicFPP.SelectedProductType
import AlgebraicFPP.HCTheorem23

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV CompactFactors
open scoped Classical
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    {γ : PairConjugation P} (K : CompactRealization A₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

open OrdinaryInduction
variable {B₀ l a : Type} [CommRing B₀] [HopfAlgebra ℂ B₀] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B₀ l} [L.Presentation]
    (T : OrdinaryInduction.NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : ClassicalFPP.Representations.{0} L)
    [AddCommGroup a] [Module ℂ a]
    (D₀ : OrdinaryInduction.SplitData T a) (ν₀ ξ : Module.Dual ℂ a)
    (hspan : T.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hi : ∀ X : T.parabolicData.parabolic, X.val ∈ P.inclusion.range →
      X ∈ T.parabolicData.parabolicPair.inclusion.range)

local notation "par" => T.parabolicData.parabolic
local notation:max "indAt" t:arg => ((T.parameterFunctor (D₀.character (ν₀ + t • ξ)) hP).obj Z)
local notation "baseInd" => ((T.parameterFunctor (D₀.character ν₀) hP).obj Z)
local notation "atOne" => (T.parameterEvaluation hP (D₀.character ν₀) Z)
local notation "ζ₀" => (splitMotion T D₀ ξ hspan hi)

include hspan hi in
set_option maxHeartbeats 1750000 in
/-- Theorem 3.12, with equation (4), for the selected residual factor of ordinary induction.
The operator data are on the ordered standard modules, in the original
order only a subquotient containing the chosen lowest type is required.
The selected constituent is preserved by a generic change of
order, including at equality of exponents. We specialize the product on
compact multiplicities at the parameter in question. Theorem 2.3
supplies the nondegenerate Levi form. -/
theorem theorem312
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (hconj : ∀ Y : g₀, γ.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (hξ : ∀ X : par, ∃ Y : par, γ.lie X.val = Y.val ∧
      ξ (D₀.projection Y) = star (ξ (D₀.projection X)))
    (ha : FiniteTypeMultiplicities Z.coaction)
    (J₀ : HC.{0} R.pair) (hs : Simple J₀) (h₀ : GK.IsSubquotient J₀.obj (baseInd))
    (μ τ : CompactType A₀) (ho : μ.Occurs (inCoordinates R J₀).coaction)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep (baseInd).coaction)) = 1)
    (H₀ : (inCoordinates (P := P) R J₀).InvariantHermitianForm γ)
    (hp : ∀ v ∈ μ.isotypic (inCoordinates R J₀).coaction,
      v ≠ 0 → 0 < (H₀.toForm v v).re)
    (hD3 : ∀ t : Ray, t ≠ zeroRay → HermitianOccurrence γ (indAt (t.val : ℂ)) μ)
    (j : IntertwiningMap (krep μ.action) (krep (baseInd).coaction))
    {W₀ : Type} [AddCommGroup W₀] [Module ℂ W₀]
    (α : RationalRepresentation A₀ W₀)
    (b : W₀ →ₗ[ℂ] g) (hb : b.rTensor A ∘ₗ α.coact = P.adjoint.coact ∘ₗ b)
    (hD4 : (scalarDirection (ξ.comp ((splitComponent T D₀ hspan hi).comp b)) ((atOne).comp j.toLinearMap)).comp
      (projectType K τ (directionTensor α μ.action)) ≠ 0)
    (S₁ S₂ : Ray → ClassicalFPP.Representations.{0} P)
    (op : ∀ t, S₁ t ⟶ S₂ t)
    (hirr : ∀ t, Simple (Representations.intertwinerImage (op t)))
    (hn : ∀ t, letI := μ.action
               letI := (S₁ t).coaction
               ∃ (i : TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) (S₁ t).V) (u : Fin μ.dim → ℂ),
                 Representations.linearMap (op t) (i u) ≠ 0)
    (changeOrder : ∀ t, GenericOrder (indAt (t.val : ℂ)) (S₁ t))
    {Ω N D D' M W : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup D'] [Module ℂ D']
    [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    (ω : Representation ℂ K.K W)
    (R₁ : ∀ t, IntertwiningMap (krep τ.action) (krep (S₁ t).coaction) ≃ₗ[ℂ] M)
    (R₂ : ∀ t, IntertwiningMap (krep τ.action) (krep (S₂ t).coaction) ≃ₗ[ℂ]
      IntertwiningMap (krep τ.action) ω)
    (ν : MeasureTheory.Measure Ω) (derived : D' →ₗ[ℂ] D) (parameter ζ direction : D →ₗ[ℂ] ℂ)
    (hcentral : direction.comp derived = 0) (split : Ω → D) (hsplit : ∀ n, split n ∈ derived.range)
    (kernel : ℝ → M → Ω → N) (B : ℂ → ℂ → M →ₗ[ℂ] N)
    (hBI : ∀ (v : ℂ) (s : ℝ), 0 < s → ∀ u,
      B v s u = ∫ n, Complex.exp ((parameter + (s : ℂ) • ζ + v • direction) (split n)) •
        kernel s u n ∂ν)
    (hBm : ∀ v u, MeromorphicOn (fun s ↦ B v s u) Set.univ)
    (regular : ℂ)
    (C : Ray → N →ₗ[ℂ] IntertwiningMap (krep τ.action) ω)
    (hfactor : ∀ t, RegularMultiplicityProduct regular
      (((R₂ t).toLinearMap.comp
        (Representations.compactMultiplicityMap K.complexPoints (krep τ.action) (op t))).comp
          (R₁ t).symm.toLinearMap) (B (t.val : ℂ)) (C t))
    (hD5 : ∀ t, LocalBranchingFactorization (krep τ.action) ω (C t))
    {AX gX B₁ : Type} [CommRing AX] [HopfAlgebra ℝ AX] [LieRing gX] [LieAlgebra ℝ gX]
    [FiniteDimensional ℝ gX] [LieAlgebra.IsSemisimple ℝ gX]
    [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] gX)] [CommRing B₁] [HopfAlgebra ℂ B₁]
    {PX : CartanPair AX gX} [RX : PX.pairCoordinates.Presentation] {X : HC.{0} RX.pair}
    {DX : CompactWeightData PX} {Q : ProperThetaStableParabolic PX B₁} [Q.ambientPair.Presentation]
    {C₁ : BottomLayerCartan DX Q} (I : ABPTV.BottomLayerInput C₁ X)
    (HX : ABPTV.InvariantHermitianForm (P := PX) RX X) (hHX : HX.Nondegenerate)
    {Au gu : Type} [CommRing Au] [HopfAlgebra ℝ Au] [LieRing gu] [LieAlgebra ℂ gu]
    {Pu : GKCoordinates (ℂ ⊗[ℝ] Au) gu} [Ru : Pu.Presentation] {γu : PairConjugation Pu}
    (Ku : CompactRealization Au) (hu : γu.coordinate = CoordinateConjugation.complexification Au)
    (Ju : HC.{0} Ru.pair) (hsu : Simple Ju)
    (PZ : LeviProductPresentation (Q.leviPairConjugation C₁.realAdjoint) γ γu
      (I.selectedLevi (ABPTV.theorem23 PX)).inducing (inCoordinates R J₀) (inCoordinates Ru Ju))
    (hmatch : (on_product PZ.coordinates (I.selectedLevi (ABPTV.theorem23 PX)).lowestType).Occurs
      (productRationalTensor μ.action (inCoordinates Ru Ju).coaction))
    (τX : CompactType AX)
    (hdom : C₁.compactDominant (I.weight + residualChange C₁ PZ.coordinates μ τ))
    (hτweight : DX.IsHighestWeight τX (I.weight + residualChange C₁ PZ.coordinates μ τ))
    (hτX : DX.IsNeighbor I.lowestType τX) :
    (∃ m, IsMultiplicityForm (IntertwiningMap.toLinearMapl (R.action τ.action) J₀.obj.compactAction) H₀.toForm m ∧
      0 < (inertia m ⊤).2) ∧
      IndefiniteOn HX.toForm (ABPTV.firstLevel (P := PX) RX DX X) := by
  have hq := theorem312_negative K T hP Z D₀ ν₀ ξ hspan hi
    hreal hconj hξ ha J₀ hs h₀ μ τ ho hm H₀ hp
    hD3 j α b hb hD4
    S₁ S₂ op hirr hn changeOrder
    ω R₁ R₂ ν derived parameter ζ direction hcentral split hsplit kernel B hBI hBm regular C hfactor hD5
  have hiq := (SectionNine.positive_negative_index_iff (P := P) (R := R) (J := J₀) K hreal H₀ τ).mp hq
  exact ⟨hiq,first_level_of_selected_occurrence K hreal J₀ hs μ τ
    H₀ hp hq
    I (ABPTV.theorem23 PX) HX hHX Ku hu Ju hsu PZ hmatch τX hdom hτweight hτX⟩

end ClassicalFPP.SectionThree
