import ClassicalFPP.ExteriorVolumeChain
import ClassicalFPP.RelativeLieChainNaturality

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

local instance determinantChainsGroup {E : Type*} [AddCommGroup E] [Module ℂ E]
    (n : ℕ) : AddCommGroup (Chains W E n) := TensorProduct.addCommGroup

local notation "Det[" m "]" => Module.Dual ℂ (⋀[ℂ]^m W)

private def extendVolume {m : ℕ} (ω : Det[m]) : ExteriorAlgebra ℂ W →ₗ[ℂ] ℂ :=
  ω.comp (⋀[ℂ]^m W).subtype.leftInverse

private theorem extendVolume_apply {m : ℕ} (ω : Det[m]) (x : ⋀[ℂ]^m W) :
    extendVolume ω x = ω x :=
  congrArg ω (LinearMap.leftInverse_apply_of_inj (⋀[ℂ]^m W).ker_subtype x)

private def volumeChainLinear (m j k : ℕ) : Det[m] →ₗ[ℂ] Chains W U j →ₗ[ℂ] Cochain W U k where
  toFun ω := volumeChainMap (extendVolume ω) j k
  map_add' ω η := by
    apply chainMap_ext
    intro a u
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.add_apply, volumeChainMap_tmul, AlternatingMap.add_apply, volumeCochain_apply,
      LinearMap.comp_apply, extendVolume, add_smul]
  map_smul' c ω := by
    apply chainMap_ext
    intro a u
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.smul_apply, volumeChainMap_tmul, AlternatingMap.smul_apply, volumeCochain_apply,
      LinearMap.comp_apply, extendVolume, smul_assoc, RingHom.id_apply]

/-- Exterior contraction with the dual determinant as a chain coefficient. -/
def determinantChainContraction (m j k : ℕ) :
    Chains W (Det[m] ⊗[ℂ] U) j →ₗ[ℂ] Cochain W U k :=
  (TensorProduct.lift (volumeChainLinear m j k)).comp
    (TensorProduct.leftComm ℂ (⋀[ℂ]^j W) (Det[m]) U).toLinearMap

@[simp] theorem determinantChainContraction_tmul (m j k : ℕ)
    (x : ⋀[ℂ]^j W) (ω : Det[m]) (u : U) :
    determinantChainContraction m j k (x ⊗ₜ[ℂ] (ω ⊗ₜ[ℂ] u)) =
      volumeChainMap (extendVolume ω) j k (x ⊗ₜ[ℂ] u) := by
  simp only [determinantChainContraction, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.leftComm_tmul, TensorProduct.lift.tmul]
  rfl

/-- In complementary degrees, contraction evaluates the volume form on the exterior product. -/
theorem determinantChainContraction_apply (j k : ℕ)
    (x : ⋀[ℂ]^j W) (ω : Det[j + k]) (u : U) (v : Fin k → W) :
    determinantChainContraction (j + k) j k (x ⊗ₜ[ℂ] (ω ⊗ₜ[ℂ] u)) v =
      ω (wedgeProduct x (exteriorPower.ιMulti ℂ k v)) • u := by
  simp only [determinantChainContraction_tmul, volumeChainMap_tmul, volumeCochain_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, extendVolume_apply]

variable [FiniteDimensional ℂ W]
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
  (hsk : ∀ x y, b y x = -b x y)

local notation "σ" => ρ - determinantCoefficientAction (E := U) b

include hsk in
/-- The signed volume identity for a variable determinant coefficient, with the usual
dual trace action on the determinant line. -/
theorem determinantChainContraction_boundary {m j k : ℕ}
    (hm : Module.finrank ℂ W = j + 1 + k)
    (τ : W →ₗ[ℂ] Module.End ℂ (Det[m] ⊗[ℂ] U))
    (hτ : ∀ x (ω : Det[m]) u, τ x (ω ⊗ₜ[ℂ] u) = ω ⊗ₜ[ℂ] (σ x u)) :
    (determinantChainContraction m j (k + 1)).comp (boundary τ b j) =
      (-1 : ℂ)^(j + 1) • (differential ρ b k).comp (determinantChainContraction m (j + 1) k) := by
  have pure (ω : Det[m]) (ξ : Chains W U (j + 1)) :
      determinantChainContraction m j (k + 1)
          (boundary τ b j (exteriorChainMap LinearMap.id (TensorProduct.mk ℂ (Det[m]) U ω) (j + 1) ξ)) =
        (-1 : ℂ)^(j + 1) • differential ρ b k
          (determinantChainContraction m (j + 1) k
            (exteriorChainMap LinearMap.id (TensorProduct.mk ℂ (Det[m]) U ω) (j + 1) ξ)) := by
    let J := exteriorChainMap (LinearMap.id : W →ₗ[ℂ] W) (TensorProduct.mk ℂ (Det[m]) U ω)
    have natural := exteriorChainMap_boundary σ b τ b LinearMap.id (TensorProduct.mk ℂ (Det[m]) U ω)
      (fun _ _ ↦ rfl) (fun x u ↦ (hτ x ω u).symm) hsk hsk j
    have e (d r : ℕ) : (determinantChainContraction m d r).comp (J d) =
        volumeChainMap (extendVolume ω) d r := by
      apply chainMap_ext
      intro a u
      simp only [LinearMap.comp_apply, J, exteriorChainMap_apply, LinearMap.id_apply,
        TensorProduct.mk_apply, determinantChainContraction_tmul]
    change determinantChainContraction m j (k + 1) (boundary τ b j (J (j + 1) ξ)) =
      (-1 : ℂ)^(j + 1) • differential ρ b k (determinantChainContraction m (j + 1) k (J (j + 1) ξ))
    have hn : J j (boundary σ b j ξ) = boundary τ b j (J (j + 1) ξ) :=
      LinearMap.congr_fun natural ξ
    have hl (d r : ℕ) (z : Chains W U d) :
        determinantChainContraction m d r (J d z) = volumeChainMap (extendVolume ω) d r z :=
      LinearMap.congr_fun (e d r) z
    rw [← hn, hl, hl]
    exact volumeChainMap_boundary (extendVolume ω) ρ b hsk hm ξ
  apply chainMap_ext
  intro a z
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']
  | tmul ω u =>
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, exteriorChainMap_apply,
      LinearMap.id_apply, TensorProduct.mk_apply] using pure ω (exteriorPower.ιMulti ℂ (j + 1) a ⊗ₜ[ℂ] u)

end ClassicalFPP.LieCochain

