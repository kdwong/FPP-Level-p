import ClassicalFPP.SectionFourCentralOriginalCartanGeometry
import ClassicalFPP.RootEquivOfCartanEquality
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CayleyCartanRoot

/-! The involution induced by the original Cartan involution on the
roots of the actual common Cartan. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos μ hμ hlen hform
local notation "P" => originalSymplecticCartanPair n
private local instance : (G).cartan.IsCartanSubalgebra := (G).isCartan

/-- The Cartan involution permutes the roots of the prescribed common
Cartan; its action on each root is pullback by the Cartan involution. -/
theorem centralOriginal_exists_thetaRoot :
    ∃ σ : Equiv.Perm (G).cartan.root,
      (∀ (beta : (G).cartan.root) (H : (G).cartan),
        (σ beta).1 H = beta.1 ((G).thetaCartan H)) ∧
      Function.Involutive σ ∧
      (∀ (beta : (G).cartan.root) (x : g),
        x ∈ rootSpace (G).cartan (beta.1 : (G).cartan → ℂ) ↔
          (P).theta.toLinearMap.baseChange ℂ x ∈
            rootSpace (G).cartan ((σ beta).1 : (G).cartan → ℂ)) := by
  let E : g ≃ₗ⁅ℂ⁆ g := complexificationLieEquiv (P).theta
  have hmap : (G).cartan.map E.toLieHom = (G).cartan := by
    exact centralCommonCartan_theta_map s hs μ hlen hform
  have hraw := exists_rootEquiv_of_complexCartan_map (G).cartan E
  obtain ⟨F, _, hspace, _⟩ := hraw
  letI : ((G).cartan.map E.toLieHom).IsCartanSubalgebra :=
    isCartanSubalgebra_map_lieEquiv (G).cartan E
  let σ : Equiv.Perm (G).cartan.root := F.trans (rootEquivOfCartanEquality hmap)
  have hweight (beta : (G).cartan.root) (H : (G).cartan) :
      (σ beta).1 H = beta.1 ((G).thetaCartan H) := by
    obtain ⟨x, hx, hxne⟩ := beta.1.exists_ne_zero
    have hxσ : E x ∈ rootSpace (G).cartan ((σ beta).1 : (G).cartan → ℂ) :=
      (rootSpace_rootEquivOfCartanEquality hmap (F beta) (E x)).mp
        ((hspace beta x).mpr hx)
    have hEx : E x ≠ 0 := by
      intro hz
      exact hxne (E.injective (hz.trans (map_zero E).symm))
    have hEH : E (((G).thetaCartan H).val) = H.val := by
      rw [← (G).theta_include ((G).thetaCartan H), (G).theta_involutive]
    have hleft := IsKilling.lie_eq_smul_of_mem_rootSpace hxσ H
    have hright := IsKilling.lie_eq_smul_of_mem_rootSpace hx ((G).thetaCartan H)
    have hcompare : (σ beta).1 H • E x = beta.1 ((G).thetaCartan H) • E x := by
      calc
        _ = ⁅H.val, E x⁆ := hleft.symm
        _ = ⁅E (((G).thetaCartan H).val), E x⁆ := by rw [hEH]
        _ = E ⁅((G).thetaCartan H).val, x⁆ :=
          (E.map_lie ((G).thetaCartan H).val x).symm
        _ = E (beta.1 ((G).thetaCartan H) • x) := congrArg E hright
        _ = _ := map_smul E _ _
    exact (smul_left_injective ℂ hEx) hcompare
  refine ⟨σ, hweight, ?_, ?_⟩
  · intro beta
    apply Subtype.ext
    apply Weight.ext
    intro H
    calc
      (σ (σ beta)).1 H = (σ beta).1 ((G).thetaCartan H) := hweight (σ beta) H
      _ = beta.1 ((G).thetaCartan ((G).thetaCartan H)) :=
        hweight beta ((G).thetaCartan H)
      _ = beta.1 H := by rw [(G).theta_involutive]
  · intro beta x
    change x ∈ rootSpace (G).cartan (beta.1 : (G).cartan → ℂ) ↔
      E x ∈ rootSpace (G).cartan ((σ beta).1 : (G).cartan → ℂ)
    exact (hspace beta x).symm.trans
      (rootSpace_rootEquivOfCartanEquality hmap (F beta) (E x))

end ClassicalFPP.SectionFour
