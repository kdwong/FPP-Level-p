import ClassicalFPP.SectionFourCentralOrdinaryIsotropicExterior
import ClassicalFPP.SectionFourSignFlagRange
import ClassicalFPP.ExteriorDirectSumDeterminant

/-! The isotropic exterior vectors belong to the highest-weight summand. -/

noncomputable section

open Module TauCeti.Comodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n k : ℕ} (s : ℕ) (hs : 2 * s ≤ n)

local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "V" => Fin n → ℂ
local notation "Line" => centralOrdinaryLineIndices (n := n) s

private theorem centralOrdinaryIsotropicExteriorVector_orderedFlag
    (L : Fin k ↪ Line) (u : Fin s → Fin 2) :
    ∃ e : Fin (s + k) ↪ Fin n,
      (centralOrdinaryIsotropicExteriorVector s hs L u =
        exteriorPower.ιMulti ℂ (s + k) (fun j ↦ centralOrdinaryIsotropicBasis s hs (e j)) ⊗ₜ[ℂ]
          exteriorPower.ιMulti ℂ s (fun j ↦ centralOrdinaryIsotropicBasis s hs
            (e (Fin.castLE (Nat.le_add_right s k) j)))) ∧
      ∀ q : Line, (centralOrdinaryLineAxis s hs q).val ∈ Set.range e ↔ q ∈ Set.range L := by
  let p (i : Fin s) : Fin n :=
    (centralOrdinaryPlaneIndex s hs (centralOrdinaryPairedAxis s hs i) i.isLt (u i)).val
  let l (j : Fin k) : Fin n := (centralOrdinaryLineAxis s hs (L j)).val
  have hp (i : Fin s) : centralSplitAxis s hs (p i) = centralOrdinaryPairedAxis s hs i :=
    (centralOrdinaryPlaneIndex s hs (centralOrdinaryPairedAxis s hs i) i.isLt (u i)).prop
  have hl (j : Fin k) : centralSplitAxis s hs (l j) = (L j).val :=
    (centralOrdinaryLineAxis s hs (L j)).prop
  have hinj : Function.Injective (Fin.append p l) := by
    apply Fin.append_injective_iff.mpr
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have hh := congrArg (centralSplitAxis s hs) hij
      rw [hp i, hp j] at hh
      exact Fin.ext (congrArg (fun q : Fin (n - s) ↦ q.val) hh)
    · intro i j hij
      have hh := congrArg (centralSplitAxis s hs) hij
      rw [hl i, hl j] at hh
      exact L.injective (Subtype.ext hh)
    · intro i j hij
      have hh := congrArg (centralSplitAxis s hs) hij
      rw [hp i, hl j] at hh
      have hv : i.val = (L j).val.val := congrArg Fin.val hh
      exact (not_lt_of_ge (L j).prop) (hv ▸ i.isLt)
  let e : Fin (s + k) ↪ Fin n := ⟨Fin.append p l, hinj⟩
  refine ⟨e, ?_, ?_⟩
  · rw [centralOrdinaryIsotropicExteriorVector, wedgeProduct_ιMulti]
    let B := centralOrdinaryIsotropicBasis s hs
    have he : Fin.append (fun i ↦ B (p i)) (fun j ↦ B (l j)) = fun j ↦ B (e j) := by
      funext j
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · simp only [e, Function.Embedding.coeFn_mk, Fin.append_left]
      · simp only [e, Function.Embedding.coeFn_mk, Fin.append_right]
    change exteriorPower.ιMulti ℂ (s + k) (Fin.append (fun i ↦ B (p i)) (fun j ↦ B (l j))) ⊗ₜ[ℂ]
      exteriorPower.ιMulti ℂ s (fun i ↦ B (p i)) = _
    rw [he]
    simp only [B, e, Function.Embedding.coeFn_mk, Fin.append_left']
  · intro q
    constructor
    · rintro ⟨i, hi⟩
      revert hi
      refine Fin.addCases (fun a ha ↦ ?_) (fun b hb ↦ ?_) i
      · change Fin.append p l (Fin.castAdd k a) = (centralOrdinaryLineAxis s hs q).val at ha
        rw [Fin.append_left] at ha
        have hh := congrArg (centralSplitAxis s hs) ha
        rw [hp a, (centralOrdinaryLineAxis s hs q).prop] at hh
        have he : a.val = q.val.val := congrArg Fin.val hh
        exact ((not_lt_of_ge q.prop) (he ▸ a.isLt)).elim
      · change Fin.append p l (Fin.natAdd s b) = (centralOrdinaryLineAxis s hs q).val at hb
        rw [Fin.append_right] at hb
        have hh := congrArg (centralSplitAxis s hs) hb
        rw [hl b, (centralOrdinaryLineAxis s hs q).prop] at hh
        exact ⟨b, Subtype.ext hh⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.natAdd s j, Fin.append_right p l j⟩

/-- Every common-orientation exterior tensor on the paired planes and a
family of distinct unpaired lines lies in the summand containing the
standard highest vector. -/
theorem centralOrdinaryIsotropicExteriorVector_mem_flag_range
    {X : Type} [AddCommGroup X] [Module ℂ X]
    (c : TauCeti.Comodule ℂ A X) (h : s + k ≤ n) (L : Fin k ↪ Line) (u : Fin s → Fin 2)
    (f : X →ₗ[ℂ] ((⋀[ℂ]^(s + k) V) ⊗[ℂ] (⋀[ℂ]^s V)))
    (hcol : f.rTensor A ∘ₗ c.coact =
      (centralNativeExteriorTensorDetInverse n (s + k) s).coact ∘ₗ f)
    (hv : centralExteriorHighestVector h ⊗ₜ[ℂ]
      centralExteriorHighestVector ((Nat.le_add_right s k).trans h) ∈ f.range) :
    centralOrdinaryIsotropicExteriorVector s hs L u ∈ f.range := by
  obtain ⟨e, he, _⟩ := centralOrdinaryIsotropicExteriorVector_orderedFlag s hs L u
  rw [he]
  exact exteriorTensorDetInverse_orderedFlag_mem_range c h (Nat.le_add_right s k)
    (centralOrdinaryIsotropicBasis s hs) e f hcol hv

/-- Each common-orientation exterior vector is nonzero when the chosen
line indices are distinct. -/
theorem centralOrdinaryIsotropicExteriorVector_ne_zero (h : s + k ≤ n)
    (L : Fin k ↪ Line) (u : Fin s → Fin 2) :
    centralOrdinaryIsotropicExteriorVector s hs L u ≠ 0 := by
  obtain ⟨e, he, _⟩ := centralOrdinaryIsotropicExteriorVector_orderedFlag s hs L u
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE h) e
    (Fin.strictMono_castLE h).injective e.injective
  let B := centralOrdinaryIsotropicBasis s hs
  let B' := B.reindex σ.symm
  have hh (j : ℕ) (hj : j ≤ s + k) :
      B'.exteriorPower j (centralExteriorSubset (hj.trans h)) =
        exteriorPower.ιMulti ℂ j (fun i ↦ B (e (Fin.castLE hj i))) := by
    rw [exteriorPower_initial_basis]
    apply congrArg (exteriorPower.ιMulti ℂ j)
    funext i
    change (B.reindex σ.symm) (Fin.castLE (hj.trans h) i) = _
    rw [Basis.reindex_apply, Equiv.symm_symm]
    exact congrArg B (hσ (Fin.castLE hj i))
  let S := centralExteriorSubset h
  let T := centralExteriorSubset ((Nat.le_add_right s k).trans h)
  have hB : (((B'.exteriorPower (s + k)).tensorProduct (B'.exteriorPower s)) (S, T)) =
      centralOrdinaryIsotropicExteriorVector s hs L u := by
    rw [Basis.tensorProduct_apply', he, hh (s + k) le_rfl, hh s (Nat.le_add_right s k)]
    simp only [Fin.castLE_refl, B]
  rw [← hB]
  exact ((B'.exteriorPower (s + k)).tensorProduct (B'.exteriorPower s)).ne_zero (S, T)

private theorem exteriorPower_embedding_eq_smul_basis
    {m : ℕ} (B : Basis (Fin n) ℂ V) (e : Fin m ↪ Fin n) :
    ∃ t : ℂ, t ≠ 0 ∧ exteriorPower.ιMulti ℂ m (fun i ↦ B (e i)) =
      t • B.exteriorPower m (Set.powersetCard.ofFinEmb m (Fin n) e) := by
  let S := Set.powersetCard.ofFinEmb m (Fin n) e
  let o := S.val.orderIsoOfFin S.prop
  let f (i : Fin m) : S.val := ⟨e i, by
    rw [Set.powersetCard.val_ofFinEmb]
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have bf : Function.Bijective f := by
    refine ⟨fun i j h ↦ e.injective (congrArg Subtype.val h), ?_⟩
    intro x
    have hx : x.val ∈ Finset.univ.map e := (congrArg (fun s : Finset (Fin n) ↦ x.val ∈ s)
      (Set.powersetCard.val_ofFinEmb m (Fin n) e)).mp x.prop
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
    exact ⟨i, Subtype.ext hi⟩
  let σ : Equiv.Perm (Fin m) := (Equiv.ofBijective f bf).trans o.symm.toEquiv
  let v (i : Fin m) := B (Set.powersetCard.ofFinEmbEquiv.symm S i)
  have hv : (fun i ↦ B (e i)) = v ∘ σ := by
    funext i
    change B (e i) = B ((o (o.symm (f i))).val)
    rw [OrderIso.apply_symm_apply]
  have hb : exteriorPower.ιMulti ℂ m v = B.exteriorPower m S := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    rfl
  change ∃ t : ℂ, t ≠ 0 ∧ exteriorPower.ιMulti ℂ m (fun i ↦ B (e i)) = t • B.exteriorPower m S
  rw [hv, AlternatingMap.map_perm, hb]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · exact ⟨1, one_ne_zero, by simp only [h, one_smul]⟩
  · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, by
      rw [h, Units.neg_smul, one_smul]
      exact (neg_one_smul ℂ (B.exteriorPower m S)).symm⟩

/-- The two isotropic exterior columns are a nonzero scalar multiple of
nested basis monomials. A real line is in the first column precisely when it
is among the specified lines. -/
theorem centralOrdinaryIsotropicExteriorVector_nested_basis
    (L : Fin k ↪ Line) (u : Fin s → Fin 2) :
    ∃ (S : Set.powersetCard (Fin n) (s + k)) (T : Set.powersetCard (Fin n) s) (t : ℂ),
      t ≠ 0 ∧ T.val ⊆ S.val ∧
      (∀ q : Line, (centralOrdinaryLineAxis s hs q).val ∈ S.val ↔ q ∈ Set.range L) ∧
      centralOrdinaryIsotropicExteriorVector s hs L u = t •
        ((centralOrdinaryIsotropicBasis s hs).exteriorPower (s + k) S ⊗ₜ[ℂ]
          (centralOrdinaryIsotropicBasis s hs).exteriorPower s T) := by
  obtain ⟨e, he, hline⟩ := centralOrdinaryIsotropicExteriorVector_orderedFlag s hs L u
  let l : Fin s ↪ Fin (s + k) :=
    ⟨Fin.castLE (Nat.le_add_right s k), (Fin.strictMono_castLE _).injective⟩
  let e' := l.trans e
  let S := Set.powersetCard.ofFinEmb (s + k) (Fin n) e
  let T := Set.powersetCard.ofFinEmb s (Fin n) e'
  let B := centralOrdinaryIsotropicBasis s hs
  obtain ⟨r, hr, hS⟩ := exteriorPower_embedding_eq_smul_basis B e
  obtain ⟨q, hq, hT⟩ := exteriorPower_embedding_eq_smul_basis B e'
  have hTS : T.val ⊆ S.val := by
    intro i hi
    rw [Set.powersetCard.val_ofFinEmb] at hi ⊢
    obtain ⟨j, _, hji⟩ := Finset.mem_map.mp hi
    exact Finset.mem_map.mpr ⟨l j, Finset.mem_univ _, hji⟩
  have hls (x : Line) : (centralOrdinaryLineAxis s hs x).val ∈ S.val ↔ x ∈ Set.range L :=
    (Set.powersetCard.mem_ofFinEmb_iff_mem_range _ _ e _).trans (hline x)
  refine ⟨S, T, r * q, mul_ne_zero hr hq, hTS, hls, ?_⟩
  change _ = (r * q) • (B.exteriorPower (s + k) S ⊗ₜ[ℂ] B.exteriorPower s T)
  rw [he, hS]
  change (r • B.exteriorPower (s + k) S) ⊗ₜ[ℂ]
    exteriorPower.ιMulti ℂ s (fun j ↦ B (e' j)) = _
  rw [hT, TensorProduct.smul_tmul_smul]

end ClassicalFPP.SectionFour
