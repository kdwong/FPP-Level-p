import AlgebraicFPP.SpinOrdinaryFamily
import ClassicalFPP.SectionSevenPrincipalSeries

/-! The whole-group principal series in Section 7 on an actual parabolic.
The ordinary parameter, the one-dimensional inducing module and
the selected Harish--Chandra modules are specified before evaluation. -/


noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra
set_option quotPrecheck false
variable {A g₀ : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {a b c d ε δ : ℕ} {α : Weight a} {β : Weight b}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)}
  {x : Fin c → ℝ} {I : Finset (Fin c)}
  {X : HC.{0} ρP.pair} {μ : CompactType A} {allowed : CompactType A → Prop}

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The opposition data are needed only in odd-odd signature. -/
inductive OrdinaryLineData (X : HC.{0} ρP.pair) (μ : CompactType A)
    (ε δ d : ℕ) (x : Fin c → ℝ) (I : Finset (Fin c))
    (allowed : CompactType A → Prop) : Prop where
  | pointwise {B l a₀ : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
      [AddCommGroup a₀] [Module ℂ a₀] {M : GKCoordinates B l} [M.Presentation]
      (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
      (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K]
      (S : OrdinaryInduction.SplitData N a₀) (ν ξ : Dual ℂ a₀)
      (J : Ray → HC.{0} ρP.pair) (init : J origin = X)
      (hP : P.AdjointDefinedOverReal)
      (h24 : ∀ t, HermitianCriterionAt (P := P) hP (ABPTV.inCoordinates ρP (J t)))
      (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
      (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
      (hproj : Function.Surjective N.parabolicData.projection)
      (ζ : Dual ℂ 𝔤) (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
      (hk : ∀ x : P.k, ζ x.val = 0)
      (hζ : ∀ x : N.parabolicData.parabolic, ζ x.val = ξ (S.projection x))
      (hZ : finrank ℂ Z.V = 1) (W : InducingWeight N Z S ν ξ)
      (hs : ∀ t, Simple (J t))
      (hsub : ∀ t, Representations.IsSubquotient (ABPTV.inCoordinates ρP (J t)) (ordinaryRay N Z (splitLine N S ν ξ) t))
      (ho : ∀ t, μ.Occurs (ABPTV.inCoordinates ρP (J t)).coaction)
      (R : OrdinarySpinRows N Z K.complexPoints d I ζ μ allowed)
      (op : ε = 1 → δ = 1 → Nonempty (SectionSeven.SplitData x I P K.complexPoints
        (ordinaryRay N Z (splitLine N S ν ξ)) (fun t ↦ ABPTV.inCoordinates ρP (J t)) μ))
      (ops : ∀ τ, allowed τ → Nonempty (Intertwiners x I (typeAt K.complexPoints τ)
        (fun t ↦ compactAt K.complexPoints (ABPTV.inCoordinates ρP (J t)))
        (LineFactor d x I) (fun _ _ _ ↦ False)))

/-- The global theorem supplies the criterion on all selected modules
of this line. -/
theorem OrdinaryLineData.mk {B l a₀ : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
      [AddCommGroup a₀] [Module ℂ a₀] {M : GKCoordinates B l} [M.Presentation]
      (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
      (K : ABPTV.CompactRealization A) [PreconnectedSpace K.K]
      (S : OrdinaryInduction.SplitData N a₀) (ν ξ : Dual ℂ a₀)
      (J : Ray → HC.{0} ρP.pair) (init : J origin = X)
      (hP : P.AdjointDefinedOverReal)
      (h24 : ABPTV.HermitianCriterionStatement.{0,0,0} P)
      (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
      (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k → x ∈ N.parabolicData.parabolicPair.inclusion.range)
      (hproj : Function.Surjective N.parabolicData.projection)
      (ζ : Dual ℂ 𝔤) (hr : ∀ x, ζ (complexificationConjugation g₀ x) = conj (ζ x))
      (hk : ∀ x : P.k, ζ x.val = 0)
      (hζ : ∀ x : N.parabolicData.parabolic, ζ x.val = ξ (S.projection x))
      (hZ : finrank ℂ Z.V = 1) (W : InducingWeight N Z S ν ξ)
      (hs : ∀ t, Simple (J t))
      (hsub : ∀ t, Representations.IsSubquotient (ABPTV.inCoordinates ρP (J t)) (ordinaryRay N Z (splitLine N S ν ξ) t))
      (ho : ∀ t, μ.Occurs (ABPTV.inCoordinates ρP (J t)).coaction)
      (R : OrdinarySpinRows N Z K.complexPoints d I ζ μ allowed)
      (op : ε = 1 → δ = 1 → Nonempty (SectionSeven.SplitData x I P K.complexPoints
        (ordinaryRay N Z (splitLine N S ν ξ)) (fun t ↦ ABPTV.inCoordinates ρP (J t)) μ))
      (ops : ∀ τ, allowed τ → Nonempty (Intertwiners x I (typeAt K.complexPoints τ)
        (fun t ↦ compactAt K.complexPoints (ABPTV.inCoordinates ρP (J t)))
        (LineFactor d x I) (fun _ _ _ ↦ False))) :
    OrdinaryLineData (P := P) X μ ε δ d x I allowed := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  refine .pointwise N Z K S ν ξ J init hP ?_ hspan hinter hproj ζ hr hk hζ
    hZ W hs hsub ho R op ops
  exact hermitianCriterionOnLine_of_statement N Z K S ν ξ J hP h24 hspan hproj hZ W hs hsub

theorem OrdinaryLineData.principal
    (L : OrdinaryLineData (P := P) X μ ε δ d x I allowed)
    (hd : d ≤ 1) (hI : I.Nonempty)
    (sym : Inner P ∨ (d = 0 ∧ c % 2 = 1 ∧ ε = 1 ∧ δ = 1))
    (T : LineTensor e α β ε δ allowed) :
    SpinPrincipalSeries e X μ α β ε δ d x I := by
  cases L with
  | pointwise N Z K S ν ξ J init hP h24 hspan hinter hproj ζ hr hk hζ hZ W hs hsub ho R op ops =>
    subst X
    letI : MeasurableSpace K.K := borel K.K
    letI : BorelSpace K.K := ⟨rfl⟩
    obtain ⟨F,_,ht⟩ := OrdinarySpinRows.family_of_pointwise N Z K S ν ξ J hP h24 hspan hinter hproj ζ
      hr hk hζ hZ W hs hsub ho hd hI R
    refine .mk (ordinaryRay N Z (splitLine N S ν ξ)) (fun t ↦ ABPTV.inCoordinates ρP (J t))
      K.complexPoints F (LinearEquiv.refl ℂ (J origin).obj.V)
      (Representations.intertwines_id _) ?_ T ht ops
    rcases sym with h | ⟨h₁,h₂,h₃,h₄⟩
    · exact Or.inl h
    exact Or.inr ⟨h₁,h₂,op h₃ h₄⟩

end ClassicalFPP.SectionSeven
