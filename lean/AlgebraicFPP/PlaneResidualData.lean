import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignatureFamily
import AlgebraicFPP.PlaneSpinMinimum
import AlgebraicFPP.FundamentalBorel
import AlgebraicFPP.OrthogonalDescent

/-! Genuineness of the selected subquotient from the odd row. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ClassicalFPP.SectionSeven
open SectionSix
open OrdinaryGrading OrthogonalAxes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

open CategoryTheory Langlands.HarishChandra
variable {s t : ℕ} {α : Weight s} {β : Weight t} (C : Cut α β)
  {A : Type} [CommRing A] [HopfAlgebra ℝ A] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))]
  [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))))
  [ρ : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)) P)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
  (hc : ∀ t : ℂ ⊗[ℝ] A, t*t=t → t=0 ∨ t=1) (hp : HasSignatureAction P)
  (K : ABPTV.CompactRealization A)
  [PreconnectedSpace K.K] [MeasurableSpace K.K] [BorelSpace K.K]
  (o : PlaneSigns (rank α β) (zeroLength β) 0 1)
  {v : FullIndex s t 0 1 → ℝ} {x : Fin (rank α β) → ℝ} {h : ℝ} {j : Fin (rank α β)}
  (Y : HC.{0} ρ.pair) {μ : CompactType A}

local notation "E₀" => Basis.ofEquivFun (signatureChosenCompactCartanEquiv (Fin 0)
  (Fin (rank α β)) (Fin 1) (Fin (zeroLength β)) P D hθ hD)

local notation "g₀" => SignatureRealLieAlgebra (Fin 0) (Fin (rank α β)) (Fin 1) (Fin (zeroLength β))

include hpos hc in
theorem mixed_residual_data (T : SpinTorus D (E₀)) (j : Fin (rank α β))
    (hn : D.HasKillingNorm) (hr : P.AdjointDefinedOverReal)
    (hμ : D.IsHighestWeight μ (C.initial (o.basis (E₀).dualBasis)))
    (hy : Simple Y) (ho : μ.Occurs (ABPTV.inCoordinates ρ Y).coaction) :
    PlaneCoordinates D (E₀) ∧ T.Genuine Y := by
  have nz : (D.h.incl ((E₀) (.inl j))).val ≠ 0 := by
    intro h
    apply (E₀).ne_zero (.inl j)
    exact Subtype.ext (Subtype.ext h)
  let : Nontrivial (ℂ ⊗[ℝ] (g₀)) := ⟨⟨_,0,nz⟩⟩
  obtain ⟨_,Q,_,⟨D₀⟩⟩ := D.fundamental_bottom hn hc hr
  let : Q.ambientPair.Presentation := ABPTV.leviGroupPresentation Q D₀.levi_isLinearlyReductive
  obtain ⟨_,G,hz⟩ := mixed_cartan P hθ D hD D₀ hpos hc T j
  refine ⟨G,?_⟩
  rw [←signedAxes_dual] at hμ
  let T₁ := T.reorient (axisFlips o)
  rcases T₁.integral_or_genuine hc (fun _ ↦ hz) ((ABPTV.inCoordinates_simple ρ Y).mp hy) ho hμ with ⟨m,hm⟩|hgen
  · let i : Fin (rank α β) ⊕ Fin (zeroLength β) := Sum.inr (Fin.castLE C.fit j)
    have hq := spin_rows_repr (signedAxes (E₀) o).dualBasis (tailWeight α C.size) 0 i
    rw [Basis.dualBasis_repr] at hq
    have hm' := hm i
    change C.initial (signedAxes (E₀) o).dualBasis (signedAxes (E₀) o i) = _ at hm'
    have eq : (m i : ℂ) = 0 + 1/2 := hm'.symm.trans (hq.trans (by simp [i]))
    have eq' : (2:ℂ) * m i = 1 := by rw [eq]; norm_num
    have eq₁ : 2 * m i = 1 := by exact_mod_cast eq'
    omega
  exact hgen

#print axioms mixed_residual_data
end ClassicalFPP.SectionSeven
