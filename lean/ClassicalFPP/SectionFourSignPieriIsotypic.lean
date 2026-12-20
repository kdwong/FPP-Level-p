import ClassicalFPP.SectionFourSignExteriorTensorPairing
import ClassicalFPP.SectionFourSignDualDetection
import ClassicalFPP.SectionFourSignFlagRange
import ClassicalFPP.SectionFourSignPieriGraded

/-! Detection on the full compact isotypic space by the exterior Pieri value. -/

noncomputable section

open Module Representation WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n a b c d : ℕ}
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "K₀" => WithConv (A →ₐ[ℂ] ℂ)
local notation "V₀" => Fin n → ℂ
local notation "E[" j "," k "]" => ((⋀[ℂ]^j V₀) ⊗[ℂ] (⋀[ℂ]^k V₀))

private local instance exteriorTensorAddCommGroup (i j : ℕ) :
    AddCommGroup E[i,j] := TensorProduct.addCommGroup

private local instance sourceAddCommGroup : AddCommGroup (E[1,1] ⊗[ℂ] E[a,b]) := by
  let _ : AddCommGroup E[1,1] := TensorProduct.addCommGroup
  let _ : AddCommGroup E[a,b] := TensorProduct.addCommGroup
  exact TensorProduct.addCommGroup

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- A nonzero complementary coordinate detects the full isotypic
space when the corresponding coordinate tensor belongs to the image
of the original compact type. -/
theorem signExteriorTensor_detects_complementary_coordinate
    {F V : Type*} [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ K₀ F) (ρ : Representation ℂ K₀ V)
    (L : ρ.dual.IntertwiningMap
      (pointRepresentation (B := A) (centralNativeExteriorTensorDetInverse n a b)))
    (i : τ.IntertwiningMap
      (pointRepresentation (B := A) (centralNativeExteriorTensorDetInverse n c d)))
    (h1 : Module.finrank ℂ V₀ = c + b) (h2 : Module.finrank ℂ V₀ = d + a)
    (ω : Module.Dual ℂ (⋀[ℂ]^(c + b) V₀)) (hω : ω ≠ 0)
    (η : Module.Dual ℂ (⋀[ℂ]^(d + a) V₀)) (hη : η ≠ 0) (B : Basis (Fin n) ℂ V₀)
    (S₁ : Set.powersetCard (Fin n) a) (S₂ : Set.powersetCard (Fin n) b)
    (T₁ : Set.powersetCard (Fin n) c) (T₂ : Set.powersetCard (Fin n) d)
    (hT₁ : T₁.val = S₂.valᶜ) (hT₂ : T₂.val = S₁.valᶜ)
    (hT : B.exteriorPower c T₁ ⊗ₜ[ℂ] B.exteriorPower d T₂ ∈ i.range)
    (φ : Module.Dual ℂ V)
    (hS : ((B.exteriorPower a).tensorProduct (B.exteriorPower b)).coord (S₁, S₂) (L φ) ≠ 0) :
    ∃ x : isotypic (K := K₀) τ ρ, φ x.val ≠ 0 := by
  let σ : Representation ℂ K₀ (E[a,b]) :=
    pointRepresentation (B := A) (centralNativeExteriorTensorDetInverse n a b)
  let γ : Representation ℂ K₀ (E[c,d]) :=
    pointRepresentation (B := A) (centralNativeExteriorTensorDetInverse n c d)
  let P : (E[a,b]) →ₗ[ℂ] Module.Dual ℂ (E[c,d]) :=
    (signExteriorTensorVolumePair ω η).flip
  obtain ⟨u, hu⟩ := hT
  obtain ⟨t, ht, he⟩ := signExteriorTensorVolumePair_complCoord h1 h2 ω hω η hη B
    T₁ T₂ S₁ S₂ hT₁ hT₂
  have hP (p : K₀) (y : E[a,b]) (z : E[c,d]) :
      P (σ p y) (γ p z) = P y z :=
    signExteriorTensorVolumePair_invariant h1 h2 ω η p.ofConv z y
  have hPu : P (L φ) (i u) ≠ 0 := by
    change signExteriorTensorVolumePair ω η (i.toLinearMap u) (L φ) ≠ 0
    have hline := (congrArg (signExteriorTensorVolumePair ω η) hu).trans he
    have heval : signExteriorTensorVolumePair ω η (i.toLinearMap u) (L φ) =
        t * ((B.exteriorPower a).tensorProduct (B.exteriorPower b)).coord (S₁, S₂) (L φ) := by
      simpa only [LinearMap.smul_apply, smul_eq_mul] using LinearMap.congr_fun hline (L φ)
    exact heval.trans_ne (mul_ne_zero ht hS)
  exact @exists_isotypic_evaluation_ne_zero_of_invariant_pairing
    K₀ F V E[a,b] E[c,d] inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    τ ρ σ γ L i P hP φ u hPu

/-- Suppose the evaluated action maps equivariantly to the moving
Pieri sum in the exterior tensor. The complementary flag then
detects the original functional on the full isotypic space. -/
theorem signPieri_detects_isotypic {F V : Type} [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : TauCeti.Comodule ℂ A F) (ρ : Representation ℂ K₀ V)
    (L : ρ.dual.IntertwiningMap
      (pointRepresentation (B := A) (centralNativeExteriorTensorDetInverse n (1 + a) (1 + b))))
    (f : F →ₗ[ℂ] E[c,d])
    (hcol : f.rTensor A ∘ₗ τ.coact = (centralNativeExteriorTensorDetInverse n c d).coact ∘ₗ f)
    (h1 : n = c + (1 + b)) (h2 : n = d + (1 + a)) (hba : b ≤ a)
    (hw : centralExteriorHighestVector (show c ≤ n by omega) ⊗ₜ[ℂ]
      centralExteriorHighestVector (show d ≤ n by omega) ∈ f.range)
    (B : Basis (Fin n) ℂ V₀)
    (S : Set.powersetCard (Fin n) a) (T : Set.powersetCard (Fin n) b)
    (hTS : T.val ⊆ S.val) (D : Finset (Fin n))
    (j : Fin n) (hj : j ∈ D) (hjS : j ∉ S.val) (hjT : j ∉ T.val)
    (φ : Module.Dual ℂ V) (t : ℂ) (ht : t ≠ 0)
    (hφ : let e (i : Fin n) := B.exteriorPower 1 (⟨{i}, by simp⟩ : Set.powersetCard (Fin n) 1)
      L φ = t • gradedSignPieri V₀ a b
        (∑ i ∈ D, (e i ⊗ₜ[ℂ] e i) ⊗ₜ[ℂ] (B.exteriorPower a S ⊗ₜ[ℂ] B.exteriorPower b T))) :
    ∃ x : isotypic (K := K₀) (pointRepresentation (B := A) τ) ρ, φ x.val ≠ 0 := by
  classical
  let S' : Set.powersetCard (Fin n) (1 + a) := ⟨insert j S.val, by
    change (insert j S.val).card = 1 + a
    rw [Finset.card_insert_of_notMem hjS, S.prop, Nat.add_comm]⟩
  let T' : Set.powersetCard (Fin n) (1 + b) := ⟨insert j T.val, by
    change (insert j T.val).card = 1 + b
    rw [Finset.card_insert_of_notMem hjT, T.prop, Nat.add_comm]⟩
  let U : Set.powersetCard (Fin n) c := ⟨T'.valᶜ, by
    change T'.valᶜ.card = c
    rw [Finset.card_compl, Fintype.card_fin, T'.prop]; omega⟩
  let W : Set.powersetCard (Fin n) d := ⟨S'.valᶜ, by
    change S'.valᶜ.card = d
    rw [Finset.card_compl, Fintype.card_fin, S'.prop]; omega⟩
  have hWU : W.val ⊆ U.val := Finset.compl_subset_compl.mpr (Finset.insert_subset_insert j hTS)
  have hd : d ≤ c := by omega
  let i : (pointRepresentation (B := A) τ).IntertwiningMap
      (pointRepresentation (B := A) (centralNativeExteriorTensorDetInverse n c d)) :=
    f.intertwiningMap_of_isIntertwiningMap _ _ (fun p v ↦ (atPoint_natural p.ofConv f hcol v).symm)
  have hi : B.exteriorPower c U ⊗ₜ[ℂ] B.exteriorPower d W ∈ i.range :=
    exteriorTensorDetInverse_nestedCoordinate_mem_range τ (by omega) hd B U W hWU f hcol hw
  let N₁ : Set.powersetCard (Fin n) (c + (1 + b)) :=
    ⟨Finset.univ, by
      change (Finset.univ : Finset (Fin n)).card = c + (1 + b)
      simpa only [Finset.card_univ, Fintype.card_fin] using h1⟩
  let N₂ : Set.powersetCard (Fin n) (d + (1 + a)) :=
    ⟨Finset.univ, by
      change (Finset.univ : Finset (Fin n)).card = d + (1 + a)
      simpa only [Finset.card_univ, Fintype.card_fin] using h2⟩
  let Ω := (B.exteriorPower (c + (1 + b))).coord N₁
  let Η := (B.exteriorPower (d + (1 + a))).coord N₂
  have hΩ : Ω ≠ 0 := by
    intro hz
    simpa [Ω] using LinearMap.congr_fun hz (B.exteriorPower (c + (1 + b)) N₁)
  have hΗ : Η ≠ 0 := by
    intro hz
    simpa [Η] using LinearMap.congr_fun hz (B.exteriorPower (d + (1 + a)) N₂)
  have hp := gradedSignPieri_moving_coordinate_ne_zero B S T D j hj hjS hjT S' T' rfl rfl
  have hcoef : ((B.exteriorPower (1 + a)).tensorProduct (B.exteriorPower (1 + b))).coord (S', T')
      (L φ) ≠ 0 := by
    rw [hφ, map_smul, smul_eq_mul]
    exact mul_ne_zero ht hp
  have hdim : Module.finrank ℂ V₀ = n := by simp
  exact signExteriorTensor_detects_complementary_coordinate _ ρ L i
    (hdim.trans h1) (hdim.trans h2) Ω hΩ Η hΗ B S' T' U W rfl rfl hi φ hcoef

end ClassicalFPP.SectionFour
