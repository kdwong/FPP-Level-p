import ClassicalFPP.ComplementaryHomology

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ClassicalFPP
universe u

variable (K : ChainComplex (ModuleCat.{u} ℂ) ℕ) (L : CochainComplex (ModuleCat.{u} ℂ) ℕ)
  (m : ℕ) (hK : ∀ n, m < n → IsZero (K.X n)) (hL : ∀ n, m < n → IsZero (L.X n))
  (e : ∀ j k, j + k = m → K.X j ≃ₗ[ℂ] L.X k)
  (hd : ∀ j k (h : j + 1 + k = m) (x : K.X (j + 1)),
    e j (k + 1) (by omega) (K.d (j + 1) j x) =
      (-1 : ℂ)^(j + 1) • L.d k (k + 1) (e (j + 1) k h x))

/-- Complementary contraction sends every cycle to a cocycle, including the endpoints. -/
def complementaryCyclesMap (j k : ℕ) (h : j + k = m) : K.cycles j ⟶ L.cycles k := by
  refine L.liftCycles' (K.iCycles j ≫ (e j k h).toModuleIso.hom) (k + 1) rfl ?_
  cases j with
  | zero =>
    have hz := hL (k + 1) (by omega)
    rw [hz.eq_of_tgt (L.d k (k + 1)) 0, comp_zero]
  | succ j =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change L.d k (k + 1) (e (j + 1) k h (K.iCycles (j + 1) x)) = 0
    have hz : K.d (j + 1) j (K.iCycles (j + 1) x) = 0 :=
      congrArg (fun f ↦ f x) (K.iCycles_d (j + 1) j)
    have he : (-1 : ℂ)^(j + 1) •
        L.d k (k + 1) (e (j + 1) k h (K.iCycles (j + 1) x)) = 0 := by
      rw [← hd j k h, hz, map_zero]
    exact (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- The cycle map uses exactly the specified complementary term map. -/
theorem complementaryCyclesMap_i (j k : ℕ) (h : j + k = m) :
    complementaryCyclesMap K L m hL e hd j k h ≫ L.iCycles k =
      K.iCycles j ≫ (e j k h).toModuleIso.hom := by
  unfold complementaryCyclesMap
  apply HomologicalComplex.liftCycles_i

/-- Passing to classes gives the existing complementary homology isomorphism. -/
theorem complementaryCyclesMap_homologyπ (j k : ℕ) (h : j + k = m) :
    complementaryCyclesMap K L m hL e hd j k h ≫ L.homologyπ k =
      K.homologyπ j ≫ (complementaryHomologyIso K L m hK hL e hd j k h).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  symm
  apply complementaryHomologyIso_apply_cycle K L m hK hL e hd j k h x
  exact (congrArg (fun f ↦ f x) (complementaryCyclesMap_i K L m hL e hd j k h)).symm

end ClassicalFPP
