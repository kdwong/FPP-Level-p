import ClassicalFPP.PairCategory
import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalFPP.PairModule

universe u

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : AlgebraicPair A g} {X Y : PairModule.{u} P}

theorem mono_of_injective (f : X ⟶ Y) (hf : Function.Injective (linearMap f)) : Mono f where
  right_cancellation := by
    intro W p q h
    apply hom_ext
    apply LinearMap.ext
    intro v
    exact hf (LinearMap.congr_fun (congrArg linearMap h) v)

theorem epi_of_surjective (f : X ⟶ Y) (hf : Function.Surjective (linearMap f)) : Epi f where
  left_cancellation := by
    intro W p q h
    apply hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := hf v
    exact LinearMap.congr_fun (congrArg linearMap h) w

/-- An injective intertwiner onto the linear kernel exhibits the categorical kernel. -/
def isLimitKernelOfRange {K : PairModule.{u} P} (f : X ⟶ Y) (i : K ⟶ X) (w : i ≫ f = 0)
    (hi : Function.Injective (linearMap i)) (hr : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f)) :
    IsLimit (KernelFork.ofι i w) := by
  let _ := mono_of_injective i hi
  refine KernelFork.IsLimit.ofι' i w ?_
  intro W k hk
  let E := LinearEquiv.ofInjective (linearMap i) hi
  have hk₀ (v : W.V) : (linearMap f) ((linearMap k) v) = 0 :=
    LinearMap.congr_fun (congrArg linearMap hk) v
  let l : W.V →ₗ[ℂ] K.V := E.symm.toLinearMap.comp
    ((linearMap k).codRestrict (LinearMap.range (linearMap i)) fun v ↦ hr ▸ LinearMap.mem_ker.mpr (hk₀ v))
  have hl : (linearMap i).comp l = (linearMap k) := by
    apply LinearMap.ext
    intro v
    exact congrArg Subtype.val (E.apply_symm_apply _)
  refine ⟨ofMap l (intertwines_of_injective_comp (morphism_intertwines i) hi (hl ▸ (morphism_intertwines k))), ?_⟩
  exact hom_ext hl

/-- A surjective intertwiner with the specified linear kernel exhibits a categorical cokernel. -/
def isColimitCokernelOfKer {D : PairModule.{u} P} (f : X ⟶ Y) (p : Y ⟶ D) (w : f ≫ p = 0)
    (hp : Function.Surjective (linearMap p)) (hk : LinearMap.ker (linearMap p) = LinearMap.range (linearMap f)) :
    IsColimit (CokernelCofork.ofπ p w) := by
  let _ := epi_of_surjective p hp
  refine CokernelCofork.IsColimit.ofπ' p w ?_
  intro W k h
  let E := (linearMap p).quotKerEquivOfSurjective hp
  have hker : LinearMap.ker (linearMap p) ≤ LinearMap.ker (linearMap k) := by
    rw [hk, LinearMap.range_le_ker_iff]
    exact congrArg linearMap h
  let l : D.V →ₗ[ℂ] W.V := ((LinearMap.ker (linearMap p)).liftQ (linearMap k) hker).comp E.symm.toLinearMap
  have hl : l.comp (linearMap p) = (linearMap k) := by
    apply LinearMap.ext
    intro v
    change (LinearMap.ker (linearMap p)).liftQ (linearMap k) hker (E.symm ((linearMap p) v)) = (linearMap k) v
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  refine ⟨ofMap l (intertwines_of_comp_surjective (morphism_intertwines p) hp (hl ▸ (morphism_intertwines k))), ?_⟩
  exact hom_ext hl

abbrev linearKernel (f : X ⟶ Y) : X.StableSubmodule := stableKernel (morphism_intertwines f)

abbrev linearImage (f : X ⟶ Y) : Y.StableSubmodule := stableImage (morphism_intertwines f)

abbrev kernelInclusion (f : X ⟶ Y) : (linearKernel f).asPairModule ⟶ X :=
  ofMap (linearKernel f).inclusion (linearKernel f).inclusion_intertwines

abbrev cokernelProjection (f : X ⟶ Y) : Y ⟶ (linearImage f).quotientPairModule :=
  ofMap (linearImage f).projection (linearImage f).projection_intertwines

theorem kernelInclusion_injective (f : X ⟶ Y) : Function.Injective (linearMap (kernelInclusion f)) := by
  let _ := X.coaction
  exact Subtype.val_injective

theorem cokernelProjection_surjective (f : X ⟶ Y) : Function.Surjective (linearMap (cokernelProjection f)) := by
  let _ := Y.coaction
  exact (linearImage f).carrier.carrier.mkQ_surjective

theorem range_kernelInclusion (f : X ⟶ Y) :
    LinearMap.range (linearMap (kernelInclusion f)) = LinearMap.ker (linearMap f) := by
  let _ := X.coaction
  let _ := Y.coaction
  change LinearMap.range (LinearMap.ker (linearMap f)).subtype = _
  exact Submodule.range_subtype _

theorem ker_cokernelProjection (f : X ⟶ Y) :
    LinearMap.ker (linearMap (cokernelProjection f)) = LinearMap.range (linearMap f) := by
  let _ := X.coaction
  let _ := Y.coaction
  change LinearMap.ker (linearImage f).carrier.carrier.mkQ = _
  rw [Submodule.ker_mkQ]
  exact TauCeti.Comodule.Hom.range_toSubmodule (toComoduleHom (morphism_intertwines f))

@[simp] theorem kernelInclusion_comp (f : X ⟶ Y) : kernelInclusion f ≫ f = 0 := by
  apply hom_ext
  change (linearMap f).comp (linearMap (kernelInclusion f)) = 0
  rw [← LinearMap.range_le_ker_iff, range_kernelInclusion]

@[simp] theorem comp_cokernelProjection (f : X ⟶ Y) : f ≫ cokernelProjection f = 0 := by
  apply hom_ext
  change (linearMap (cokernelProjection f)).comp (linearMap f) = 0
  rw [← LinearMap.range_le_ker_iff, ker_cokernelProjection]

def kernelInclusion_isLimit (f : X ⟶ Y) :
    IsLimit (KernelFork.ofι (kernelInclusion f) (kernelInclusion_comp f)) :=
  isLimitKernelOfRange f _ _ (kernelInclusion_injective f) (range_kernelInclusion f)

def cokernelProjection_isColimit (f : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ (cokernelProjection f) (comp_cokernelProjection f)) :=
  isColimitCokernelOfKer f _ _ (cokernelProjection_surjective f) (ker_cokernelProjection f)

instance : HasKernels (PairModule.{u} P) where
  has_limit f := ⟨⟨_, kernelInclusion_isLimit f⟩⟩

instance : HasCokernels (PairModule.{u} P) where
  has_colimit f := ⟨⟨_, cokernelProjection_isColimit f⟩⟩

theorem injective_of_mono (f : X ⟶ Y) [Mono f] : Function.Injective (linearMap f) := by
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro v hv
  apply (Submodule.mem_bot ℂ).mpr
  let _ := X.coaction
  let _ := Y.coaction
  have h : kernelInclusion f = 0 := (cancel_mono f).mp (by simp)
  exact LinearMap.congr_fun (congrArg linearMap h) (⟨v, hv⟩ : (linearKernel f).asPairModule.V)

theorem surjective_of_epi (f : X ⟶ Y) [Epi f] : Function.Surjective (linearMap f) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  intro v _
  rw [← ker_cokernelProjection f]
  have h : cokernelProjection f = 0 := (cancel_epi f).mp (by simp)
  exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (congrArg linearMap h) v)

instance : IsNormalMonoCategory (PairModule.{u} P) where
  normalMonoOfMono f _ :=
    ⟨⟨_, cokernelProjection f, comp_cokernelProjection f,
      isLimitKernelOfRange _ f _ (injective_of_mono f) (ker_cokernelProjection f).symm⟩⟩

instance : IsNormalEpiCategory (PairModule.{u} P) where
  normalEpiOfEpi f _ :=
    ⟨⟨_, kernelInclusion f, kernelInclusion_comp f,
      isColimitCokernelOfKer _ f _ (surjective_of_epi f) (range_kernelInclusion f).symm⟩⟩

end ClassicalFPP.PairModule

