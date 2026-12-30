import AlgebraicFPP.HCFirstLevel
import AlgebraicFPP.Coordinates

/-! Restriction of an entire isotypic space under a compact intertwiner. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
open ABPTV

variable {G K U V W : Type} [Group G] [Group K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G U} {ρ : Representation ℂ G V}
  {σ : Representation ℂ K W}

theorem map_isotypic {f : V →ₗ[ℂ] W} {L : Submodule ℂ W}
    (h : ∀ a : π.IntertwiningMap ρ, ∀ u, f (a u) ∈ L) :
    ∀ v ∈ isotypic π ρ, f v ∈ L := by
  rintro _ ⟨t,rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]; exact L.zero_mem
  | add x y hx hy => rw [map_add,map_add]; exact L.add_mem hx hy
  | tmul a u => exact h a u

theorem compact_stable (r : G) :
    ∀ v ∈ isotypic π ρ, ρ r v ∈ isotypic π ρ := by
  refine map_isotypic fun a u ↦ ?_
  exact ⟨a ⊗ₜ[ℂ] π r u,LinearMap.congr_fun (a.isIntertwining' r) u⟩

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} (R : P.pairCoordinates.Presentation)

/-- The indicated types span the restriction of π. -/
def Branches (ι : R.K →* G) (π : Representation ℂ G U)
    (B : CompactType A₀ → Prop) : Prop :=
  (⨆ δ : CompactType A₀, ⨆ (_ : B δ), isotypic (R.action δ.action) (π.comp ι)) = ⊤

variable {R} {ι : R.K →* G} {B : CompactType A₀ → Prop}
  {Y : Representation ℂ R.K W}

theorem Branches.maps (h : Branches R ι π B) (J : Representation.IntertwiningMap (ρ.comp ι) Y)
    (L : Submodule ℂ W) (hL : ∀ δ, B δ → isotypic (R.action δ.action) Y ≤ L) :
    ∀ v ∈ isotypic π ρ, J v ∈ L := by
  refine map_isotypic (f := J.toLinearMap) fun a u ↦ ?_
  let b : Representation.IntertwiningMap (π.comp ι) (ρ.comp ι) :=
    ⟨a.toLinearMap, fun k ↦ a.isIntertwining' (ι k)⟩
  have hall : (⊤ : Submodule ℂ U) ≤ L.comap (J.comp b).toLinearMap := by
    rw [← show _ = (⊤ : Submodule ℂ U) from h]
    refine iSup_le fun δ ↦ iSup_le fun hδ ↦ ?_
    exact map_isotypic (f := (J.comp b).toLinearMap) fun f x ↦
      hL δ hδ ⟨(J.comp b).comp f ⊗ₜ[ℂ] x,rfl⟩
  exact hall (Submodule.mem_top (R := ℂ) (x := u))

/-- Either the form is extended, or the two summands of an induced
representation carry the conjugate forms. -/
def ExtendedForm (ρ : Representation ℂ G V) (J : V →ₗ[ℂ] W)
    (H : V → ℝ) (F : W → ℝ) : Prop :=
  (∀ v, H v = F (J v)) ∨ ∃ r, ∀ v, H v = F (J v) + F (J (ρ r v))

theorem ExtendedForm.negative {J : V →ₗ[ℂ] W} {H : V → ℝ} {F : W → ℝ}
    (h : ExtendedForm ρ J H F) (hneg : ∃ v ∈ isotypic π ρ, H v < 0) :
    ∃ v ∈ isotypic π ρ, F (J v) < 0 := by
  obtain ⟨v,hv,hn⟩ := hneg
  rcases h with he|⟨r,he⟩
  · exact ⟨v,hv,(he v) ▸ hn⟩
  rw [he] at hn
  rcases lt_or_ge (F (J v)) 0 with h₁|h₁
  · exact ⟨v,hv,h₁⟩
  exact ⟨ρ r v,compact_stable r v hv,lt_of_le_of_lt (le_add_of_nonneg_left h₁) hn⟩

end ClassicalFPP.SectionNine
