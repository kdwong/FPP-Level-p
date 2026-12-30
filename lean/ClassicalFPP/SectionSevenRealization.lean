import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionSevenDeformation
import ClassicalFPP.SectionSevenSource
import ClassicalFPP.SectionSevenLineRows
import ClassicalFPP.SectionSevenNormal

/-! The two residual factors in the original compact coordinates. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFive (minusculeShift)
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3000
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing
variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {A₀ g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P₀ : CartanPair A₀ g} [ρP₀ : P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}
  {c d : ℕ} {x : Fin c → ℝ} {I : Finset (Fin c)}

/-- The minimal factor, including its identification with the
original module or the selected product in the non-inner case.
The positions are required only on occurring compact types. -/
inductive LineRealization (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP₀.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (α : Weight a) (β : Weight b) (ε δ d : ℕ) (x : Fin c → ℝ) (I : Finset (Fin c)) : Prop where
  | mk {A g₀ K : Type} [CommRing A] [HopfAlgebra ℝ A]
      [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
      [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      (P : CartanPair A g₀) [ρP : P.pairCoordinates.Presentation] (S J : Ray → Representations.{0} P.pairCoordinates)
      (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
      (U : CompactType A) (F : Family P κ S J U) (allowed : CompactType A → Prop)
      (symmetry : Inner P ∨ (d = 0 ∧ c % 2 = 1 ∧
        AtOrigin D X h23 (P.pairCoordinatesConjugation F.real) (J origin) ∧
        Nonempty (SplitData x I P κ S J U)))
      (T : LineTest (n := CompactType.dim) d I (restriction F.action)
        (typeAt κ U) (typeAt κ) allowed)
      (ops : ∀ ν, allowed ν → Nonempty (Intertwiners x I (typeAt κ ν)
        (fun t ↦ compactAt κ (J t)) (LineFactor d x I) (fun _ _ _ ↦ False)))
      (loc : ∀ ν, allowed ν → ν.Occurs (J origin).coaction →
        ∃ w w', LineRows α β ε δ w w' ∧
          SpinPosition D X μ (spinRows e α β) (shiftedRows e w w' - spinRows e α β)
            h23 (P.pairCoordinatesConjugation F.real) (J origin) U ν)

theorem minimal_transfer (hr : RealRows e) (rule : SpinVectorRule e ε δ)
    (hα : Antitone α) (hβ : Antitone β)
    (hμ : D.IsHighestWeight μ (spinRows e α β))
    (hlow : D.IsLowest (ABPTV.inCoordinates ρP₀ X).coaction μ)
    (H : ABPTV.InvariantHermitianForm ρP₀ X) (hH : H.Nondegenerate)
    (M : LineMotion d x I) (R : LineRealization e X μ h23 α β ε δ d x I) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP₀ D X) := by
  cases R with
  | mk P S J κ U F allowed symmetry T ops loc =>
    have h : F.LineSymmetry d x I := by
      rcases symmetry with hi | ⟨hd, hc, ho, hs⟩
      · exact Or.inl hi
      exact Or.inr ⟨hd, hc, ho.hermitian H hH (F.irreducible origin) (F.admissible origin)
        F.realization, hs⟩
    obtain ⟨ν, ha, signs⟩ := F.minimal_deformation M h T ops
    obtain ⟨w, w', hw, pos⟩ := loc ν ha (occurs_of_signs signs)
    obtain ⟨up, down⟩ := hw.neighbors hα hβ
    exact spin_factor_indefinite e hr rule hα hβ hμ hlow H hH up down
      (F.irreducible origin) (F.admissible origin) F.realization pos signs

variable {C : Cut α β} {y : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}

/-- In the exceptional case there is just one proposed change.
The Levi weight identification is independent of its sign. -/
inductive PlaneRealization (e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h))
    (X : HC.{0} ρP₀.pair) (μ : CompactType A₀) (h23 : ABPTV.Theorem23Statement P₀)
    (C : Cut α β) (y : Fin (rank α β) → ℝ) (h : ℝ) (j : Fin (rank α β)) : Prop where
  | mk {A g₀ K : Type} [CommRing A] [HopfAlgebra ℝ A]
      [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
      [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
      (P : CartanPair A g₀) [ρP : P.pairCoordinates.Presentation] (S J : Ray → Representations.{0} P.pairCoordinates)
      (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
      (U τ : CompactType A) (F : Family P κ S J U) (hi : Inner P)
      (T : PlaneTest C.degree (moving C.degree y h) j (restriction F.action)
        (typeAt κ U) (typeAt κ τ))
      (L : Intertwiners y (moving C.degree y h) (typeAt κ τ) (fun t ↦ compactAt κ (J t))
        (PlaneFactor C.degree y h j) (Inversion C.degree y h j))
      (loc : τ.Occurs (J origin).coaction →
        SpinPosition D X μ (spinRows e α β)
          (shiftedRows e (minusculeShift α (.inl (tailIndex C.size j)))
            (fun k ↦ (β k : ℤ)) - spinRows e α β)
          h23 (P.pairCoordinatesConjugation F.real) (J origin) U τ)

theorem plane_transfer (hr : RealRows e) (rule : SpinVectorRule e 0 1)
    (hμ : D.IsHighestWeight μ (spinRows e α β))
    (hlow : D.IsLowest (ABPTV.inCoordinates ρP₀ X).coaction μ)
    (H : ABPTV.InvariantHermitianForm ρP₀ X) (hH : H.Nondegenerate)
    (B : Planes (multiplicity α β) C.degree y h) (sel : Selected C y h j)
    (R : PlaneRealization e X μ h23 C y h j) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP₀ D X) := by
  cases R with
  | mk P S J κ U τ F hi T L loc =>
    have signs := F.exceptional_deformation B sel.toFirstDegree sel.moves hi T L
    obtain ⟨up, down⟩ := sel.neighbors
    exact spin_factor_indefinite e hr rule C.even C.odd hμ hlow H hH up down
      (F.irreducible origin) (F.admissible origin) F.realization (loc (occurs_of_signs signs)) signs

end ClassicalFPP.SectionSeven
