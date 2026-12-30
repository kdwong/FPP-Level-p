import SharedGK.Modules.Basic
import AlgebraicFPP.StarFactorComparisons
import AlgebraicFPP.CoveredHermitianFactor
import AlgebraicFPP.StarWholePosition
import AlgebraicFPP.StarSeries
import AlgebraicFPP.ExteriorPositions
import ClassicalFPP.SectionEightRetainedBlock

/-! The retained determinant character on a product covering a Levi subgroup. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {n d : ℕ} {t : ℤ}
  {ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A)} {X : HC.{0} (ambient P ha)}
  {C : StarCoordinates D n} {μ : CompactType A}
  {m : Fin n → ℤ} {hm : Antitone m} {hp : ∀ i j, m i % 2 = m j % 2}

local notation "E" => ambientPresentation P ha
local notation "S" => Sites.ofWeight m hm hp

variable {A₁ g₁ A₂ g₂ B : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing g₁] [LieAlgebra ℝ g₁]
  [FiniteDimensional ℝ g₁] [IsSemisimple ℝ g₁] [IsKilling ℂ (ℂ ⊗[ℝ] g₁)]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₁)] {P₁ : CartanPair A₁ g₁}
  [R₁ : P₁.pairCoordinates.Presentation] {D₁ : CompactWeightData P₁} [Nontrivial (Fin d)]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing g₂] [LieAlgebra ℂ g₂]
  {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation] {γ₂ : PairConjugation P₂}
  {W : Representations.{0} P₂} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {U : BottomLayerCartan D Q} {J : HC.{0} R₁.pair} {δ₁ : CompactType A₁} {σ : CompactType A₂}
  (L : Longest (Sites.ofWeight m hm hp) d t)
  (C₁ : StarCoordinates D₁ d) {z : Fin d → ℝ} (T : DiagonalChamber C₁ z)
  (K₁ : CompactRealization A₁)
  (hK : ∀ a : ℂ ⊗[ℝ] A₁, a * a = a → a = 0 ∨ a = 1)
  (hP : P₁.AdjointDefinedOverReal)
  (hJ : Simple J) (hH : ∃ H, HermitianOn (ambientPresentation P ha) X H)
  (ho : δ₁.Occurs (inCoordinates R₁ J).coaction)
  (hw : D₁.IsHighestWeight δ₁ (C₁.weight (fun _ ↦ t)))
  (real₂ : SectionFive.CompactRealization γ₂) (irr : W.IsIrreducible) (occ : σ.Occurs W.coaction)

local notation "η₁" => C₁.weight (fun _ ↦ t)
local notation "γ₁" => P₁.pairCoordinatesConjugation hP
local notation "χ₁" => T.ordinaryCartan.centralCharacter
local notation "ι₁" => L.toRetains.extendWeight C C₁

include K₁ hK hP hJ hH ho hw real₂ irr occ in
/-- An identification of Cartan coordinates on the two factors and the
infinitesimal character of the first factor determine the residual spectrum
and all its required compact comparisons. -/
theorem starResidualData_of_cover {r δ : ℕ} (hd : d = 2*(r+1) + δ) (hδ : δ ≤ 1)
    (hr : ∀ i, complexificationConjugation g₁ (C₁.splitAxis hd i) = C₁.splitAxis hd i)
    (ψ : T.ordinaryCartan.rootSystem.rootSpan ℝ)
    (hχ : HasInfinitesimalCharacter J.obj.lieAction ((χ₁) ψ.val))
    (v : Fin n → ℝ) (hv : ∀ i, |v (L.index i)| = |(T.basis.repr ψ.val i).re|)
    (I : ABPTV.BottomLayerInput (R := (E)) U X) :
    letI := (E)
    ∀ (hμ : I.lowestType = μ) (hη : I.weight = C.weight m)
    (M : SectionSeven.LeviCover (Q.leviPairConjugation U.realAdjoint)
      (γ₁) γ₂ (I.selectedLevi (ABPTV.theorem23 P (ρX := (E)))).inducing (inCoordinates R₁ J) W)
    (F : ExteriorCartan U M.map.coordinates σ
      ((I.selectedLevi (ABPTV.theorem23 P (ρX := (E)))).lowestWeight - (ι₁) (η₁)))
    (hf : ∀ (τ : CompactType A₁) (ξ : Module.Dual ℂ D₁.h),
      D₁.IsHighestWeight τ ξ → F.FirstHighest τ ((ι₁) ξ)),
    StarResidualData ha X C μ L v := by
  letI := (E)
  intro hμ hη M F hf
  have hHJ := I.hermitian_first_factor (ABPTV.theorem23 P) hP M hJ (K₁.real_points hP) hH
  have h₀ := L.toRetains.longest_scalar
  obtain ⟨x,e,hx,hn,hs,hc⟩ := star_factor_comparisons C₁ K₁ hK hP hJ hHJ ho hw h₀
    T hd hδ hr ψ hχ
  refine ⟨r+1,δ,x,e,hδ,hx,hn,fun k ↦ (hv (e k)).trans (hs k),?_⟩
  intro hd' ε hε
  obtain ⟨τ,hτ,hcomp⟩ := hc ε (hε.scalar L.toRetains)
  refine .mk (L := R₁) J δ₁ τ hJ (K₁.real_points hP) ?_ ?_
  · intro h₁ h₂
    have h := ExteriorCartan.covered_position (h23 := ABPTV.theorem23 P)
      I hμ hη (K₁.real_points hP) real₂ irr occ M F (hf _ _ hw) (hf _ _ hτ) h₁ h₂
    rwa [L.toRetains.extended_change C C₁ hd' hε] at h
  intro k hk
  have he : r = k := Nat.succ.inj hk
  subst k
  exact hcomp

end ClassicalFPP.ABPTV
