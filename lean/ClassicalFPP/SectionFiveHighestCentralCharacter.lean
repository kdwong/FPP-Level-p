import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveVermaEvaluation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HomogeneousChevalleyLifting

/-! Central characters of Borel eigenvectors and their shifted Weyl orbits. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

variable (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (hb : h ≤ b) (H : h)
  (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
  (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : h →ₗ⁅ℂ⁆ ℂ)
  (hd : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
  (pHC : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ h)
  (hpHC : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g),
    z.val - UniversalEnvelopingAlgebra.lift ℂ ((ι).comp h.incl) (pHC z) ∈
      Submodule.span ℂ {a : UniversalEnvelopingAlgebra ℂ g |
        ∃ (X : positiveRootSubalgebra h (-H)) (u : UniversalEnvelopingAlgebra ℂ g), a = ι (X : g) * u})

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (UniversalEnvelopingAlgebra ℂ g) V] [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V]
  [SMulCommClass (UniversalEnvelopingAlgebra ℂ g) ℂ V]

include hb H hc hd hpHC

set_option maxHeartbeats 1200000 in
theorem highest_vector_center_evaluation (v : V)
    (hv : ∀ X : b, ι (X : g) • v = d X 1 • v) (z : Subalgebra.center ℂ U) :
    (z : U) • v = UniversalEnvelopingAlgebra.lift ℂ χ (pHC z) • v := by
  let f : ℂ →ₗ[ℂ] V := LinearMap.toSpanSingleton ℂ V v
  have hf (X : b) (c : ℂ) : f (d X c) = ι (X : g) • f c := by
    have hdX : d X c = c • d X 1 := by simpa using (d X).map_smul c (1 : ℂ)
    change d X c • v = ι (X : g) • (c • v)
    rw [hdX, smul_assoc, smul_comm (ι (X : g)) c, hv]
  obtain ⟨F, hF, _⟩ := existsUnique_compactLieInduced_lift b d f hf
  let G := F.ker.liftQ F le_rfl
  have hG : G (F.ker.mkQ (compactLieInducedGenerator b d 1)) = v := by
    simpa [G, f] using hF 1
  have he := verma_quotient_center_evaluation h b hb H hc d χ hd pHC hpHC F.ker z
    (F.ker.mkQ (compactLieInducedGenerator b d 1))
  calc
    (z : U) • v = G ((z : U) • F.ker.mkQ (compactLieInducedGenerator b d 1)) := by
      rw [G.map_smul, hG]
    _ = G (UniversalEnvelopingAlgebra.lift ℂ χ (pHC z) •
        F.ker.mkQ (compactLieInducedGenerator b d 1)) := congrArg G he
    _ = UniversalEnvelopingAlgebra.lift ℂ χ (pHC z) • v := by
      rw [← hG]
      exact (G.restrictScalars ℂ).map_smul _ _

theorem highest_vector_centralCharacter (v : V) (hne : v ≠ 0)
    (hv : ∀ X : b, ι (X : g) • v = d X 1 • v)
    (ζ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ)
    (hζ : ∀ (z : Subalgebra.center ℂ U) (x : V), (z : U) • x = ζ z • x) :
    (UniversalEnvelopingAlgebra.lift ℂ χ).comp pHC = ζ := by
  ext z
  exact smul_left_injective ℂ hne
    ((highest_vector_center_evaluation h b hb H hc d χ hd pHC hpHC v hv z).symm.trans (hζ z v))

theorem highest_weights_same_shifted_orbit
    (hreg : ∀ α : h.root, (α.1 (-H)).re ≠ 0)
    (e : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (ψ : h →ₗ⁅ℂ⁆ ℂ)
    (he : ∀ Y : h, e (h.inclusion hb Y) 1 = ψ Y)
    (v w : V) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvc : ∀ X : b, ι (X : g) • v = d X 1 • v)
    (hwc : ∀ X : b, ι (X : g) • w = e X 1 • w)
    (ζ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ)
    (hζ : ∀ (z : Subalgebra.center ℂ U) (x : V), (z : U) • x = ζ z • x) :
    let P := IsKilling.rootSystem h
    let ρ : Module.Dual ℂ h := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
      (fun α : h.root ↦ 0 < (α.1 (-H)).re), P.root α
    ∃ s : P.weylGroup, χ.toLinearMap - ρ =
      RootPairing.Equiv.weightEquiv P P s.1 (ψ.toLinearMap - ρ) := by
  obtain ⟨T, σ, hT, hσ, himage, horbit⟩ :=
    opposite_harishChandra_surjective h (-H) hreg pHC hpHC
  apply (horbit χ ψ).mp
  exact (highest_vector_centralCharacter h b hb H hc d χ hd pHC hpHC v hv hvc ζ hζ).trans
    (highest_vector_centralCharacter h b hb H hc e ψ he pHC hpHC w hw hwc ζ hζ).symm

end ClassicalFPP.SectionFive
