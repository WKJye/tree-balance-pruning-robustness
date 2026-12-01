import ExtensionTreeKernel

/-! E07 conditional relative entropy on an actual rooted prefix tree.
The full topology determines the degree in each logarithm; the allowed
terminal set can contain positive-weight ancestors as well as leaves. -/
namespace TreeInference.Addressed.Sensitivity
open Finset
noncomputable section

def edges (s : Finset Address) := (s.biUnion pathEdges).erase []

abbrev Edge (s : Finset Address) := {e // e ∈ edges s}
abbrev Terminal (s : Finset Address) := {i // i ∈ s}

def child (s : Finset Address) (e : Edge s) : Finset (Terminal s) :=
  univ.filter (fun i => e.val <+: i.val)

def parent (s : Finset Address) (e : Edge s) : Finset (Terminal s) :=
  univ.filter (fun i => e.val.dropLast <+: i.val ∧ e.val.dropLast ≠ i.val)

def degree (topology : Finset Address) (v : Address) :=
  ((edges topology).filter (fun e => e.dropLast=v)).card

def base (topology s : Finset Address) (e : Edge s) : ℝ :=
  Real.log (degree topology e.val.dropLast)

theorem child_subset (s : Finset Address) (e : Edge s) : child s e⊆parent s e := by
  intro i hi
  have h := (mem_filter.mp hi).2
  apply mem_filter.mpr
  refine ⟨mem_univ _,(List.dropLast_prefix e.val).trans h,?_⟩
  have hn : e.val ≠ [] := (mem_erase.mp e.property).1
  have hl := List.length_pos_iff.mpr hn
  have hle : e.val.length ≤ i.val.length := h.length_le
  intro he
  have he' := congrArg List.length he
  rw [List.length_dropLast] at he'
  omega

theorem edge_mass_pos (s : Finset Address) (p : Terminal s→ℝ) (hp : ∀i,0<p i)
    (e : Edge s) : 0<branchMass (child s e) p := by
  have hex := mem_biUnion.mp (mem_erase.mp e.property).2
  obtain ⟨i,hi,hpre⟩ := hex
  let j : Terminal s := ⟨i,hi⟩
  have hj : j∈child s e := mem_filter.mpr ⟨mem_univ _,(mem_pathEdges _ _).mp hpre⟩
  exact (hp j).trans_le (single_le_sum (fun a _ => (hp a).le) hj)

private theorem prefixes_nodup (i : Address) : i.inits.Nodup := by
  induction i with
  | nil => simp [List.inits]
  | cons a t ih =>
    rw [List.inits_cons,List.nodup_cons]
    exact ⟨by simp,ih.map (fun x y h => (List.cons.inj h).2)⟩

theorem edgeCount (s : Finset Address) (i : Terminal s) :
    (∑ e : Edge s, if e.val <+: i.val then 1 else 0 : ℕ)=i.val.length := by
  rw [sum_coe_sort (edges s) (fun e => if e <+: i.val then (1:ℕ) else 0)]
  have hfilter : (edges s).filter (fun e => e <+: i.val) = (pathEdges i.val).erase [] := by
    ext e
    simp only [edges,mem_filter,mem_erase,mem_biUnion,mem_pathEdges]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,i.val,i.property,h.2⟩,h.2⟩⟩
  have hnil : ([] : Address) ∈ pathEdges i.val := (mem_pathEdges _ _).mpr ⟨i.val,rfl⟩
  simp only [sum_boole,hfilter,Nat.cast_id]
  rw [card_erase_of_mem hnil]
  change i.val.inits.toFinset.card - 1 = i.val.length
  rw [List.toFinset_card_of_nodup (prefixes_nodup _),List.length_inits,Nat.add_sub_cancel]

/-- Double counting the strictly descending edges gives the original
denominator even if an internal node has nonzero self-mass. -/
theorem denominator_depth (s : Finset Address) (p : Terminal s→ℝ) :
    (∑ e : Edge s, branchMass (child s e) p) = ∑ i,p i*i.val.length := by
  simp only [branchMass,child,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hh : (∑ e : Edge s, if e.val <+: i.val then (1:ℝ) else 0)=i.val.length := by
    exact_mod_cast edgeCount s i
  rw [←hh,mul_sum]
  exact sum_congr rfl fun e _ => by split <;> simp_all

def originalScore (topology s : Finset Address) (p : Terminal s→ℝ) : ℝ :=
  entropyNumerator (child s) (parent s) (base topology s) p /
    ∑ e : Edge s, branchMass (child s e) p

/-- With positive mass on the allowed reference terminals, all branch
incidence, degrees and endpoint depths in the finite perturbation theorem
are calculated from the input paths. -/
theorem fixed_tree_identity (topology s : Finset Address) (p q : Terminal s→ℝ)
    (hp : ∀ i,0<p i) (hq : ∀i,0≤q i)
    (dp : (∑i : Terminal s,(i.val.length:ℝ)*p i) ≠ 0)
    (dq : (∑i : Terminal s,(i.val.length:ℝ)*q i) ≠ 0) :
    let D := fun w : Terminal s→ℝ => ∑i : Terminal s,(i.val.length:ℝ)*w i
    let g := fun i : Terminal s => (pathCost (child s) (parent s) (base topology s) p i -
      originalScore topology s p*i.val.length)/D p
    D q*(originalScore topology s q-originalScore topology s p) =
      D p*(∑i,g i*(q i-p i))-conditionalKL (child s) (parent s) (base topology s) q p := by
  have hsum (w : Terminal s→ℝ) : (∑ e : Edge s,branchMass (child s e) w) =
      ∑i : Terminal s, (i.val.length:ℝ)*w i := by simp only [denominator_depth,mul_comm]
  simp only [originalScore,hsum]
  exact score_change_conditionalKL _ _ _ p q (fun i => i.val.length) (child_subset s)
    (edge_mass_pos s p hp) (fun i => (hp i).le) hq dp dq

end
end TreeInference.Addressed.Sensitivity
