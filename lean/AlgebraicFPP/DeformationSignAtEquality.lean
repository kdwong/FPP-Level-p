import SharedGK.Modules.Basic
import AlgebraicFPP.ResidualImageAtEquality
import AlgebraicFPP.HermitianSelection
import AlgebraicFPP.PrescribedDeformation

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

open ABPTV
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
/-- The first assertion of Theorem 3.12. Regularity of the internal factor
at the parameter follows from (D5) and regularity of the product. -/
theorem theorem312_negative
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
    (hD5 : ∀ t, LocalBranchingFactorization (krep τ.action) ω (C t)) :
    SectionNine.NegativeIndexAtLeast H₀.toForm J₀.obj.compactAction (R.action τ.action) 1 := by
  obtain ⟨J,heq,hJ,hsub,hμ⟩ :=
    ordinary_constituent_family K T hP Z D₀ ν₀ ξ hspan hi ha μ hm J₀ hs h₀ ho
  subst J₀
  obtain ⟨H,hnorm,hpos⟩ := normalize_deformation K T hP Z D₀ ν₀ ξ hspan hi
    hreal J hJ hsub μ hμ hm H₀ hp
    (fun t ht ↦ hermitian_along_ray K T hP Z D₀ ν₀ ξ hspan hi μ hm hD3 t ht
      (J t) (hJ t) (hsub t) (hμ t))
  have hd := split_differential_detection K T hP Z D₀ ν₀ ξ hspan hi μ τ j α b hb
    ((splitComponent T D₀ hspan hi).comp b) (fun w ↦ splitComponent_spec T D₀ hspan hi (b w)) hD4
  have he := compact_picture_of_ordinary_induction K T hP Z D₀ ν₀ ξ hspan hi
  have hq := negative_index_of_meromorphic_order K hreal hconj (baseInd)
    (fun t ↦ indAt t) J hJ hsub μ τ hμ hm H hpos (atOne) he.2
    ζ₀ (splitMotion_real T D₀ ξ hspan hi hξ)
    (fun t ↦ T.parameterEvaluation hP (D₀.character (ν₀ + t • ξ)) Z) he.1 j hd
    S₁ S₂ op hirr hn changeOrder
    ω R₁ R₂ ν derived parameter ζ direction hcentral split hsplit kernel B hBI hBm regular C hfactor hD5
  rw [hnorm] at hq
  exact hq

end ClassicalFPP.SectionThree
