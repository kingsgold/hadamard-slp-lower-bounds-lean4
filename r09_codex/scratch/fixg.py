from pathlib import Path
p=Path('lean/Geometry.lean')
s=p.read_text().replace('simp; induction ys <;> simp_all','simp only [nil]; induction ys with\n    | nil => rfl\n    | cons y ys ih => simp only [cons,Nat.zero_add,ih]').replace('if_pos he','he,↓reduceIte').replace('cases a.2 <;> cases b.2 <;> cases h a.1 b.1 <;> simp_all','exact (show ∀ x y z : Bool, x ^^ y = z → x ^^ z = y by decide) _ _ _ e').replace('| nil => decide\n','| nil => simp\n')
a=s.index('  by_cases h : a ≠ 0')
b=s.index('def same3',a)
s=s[:a]+'''  apply Classical.byContradiction
  intro hn
  let xs : List S := [(a,false),(b,false),(c,false),(d',false)]
  have bound : total U (fun _ => 1) ≤ total U (hits xs) := by
    apply mono
    intro i
    apply positive (x := (i,false))
    simp [xs]
    by_cases e : a = i
    · exact Or.inl e.symm
    by_cases f : b = i
    · exact Or.inr (Or.inl f.symm)
    by_cases g : c = i
    · exact Or.inr (Or.inr (Or.inl g.symm))
    by_cases m : d' = i
    · exact Or.inr (Or.inr (Or.inr m.symm))
    exact False.elim (hn ⟨i,e,f,g,m⟩)
  rw [mass] at bound
  exact (by decide : ¬20 ≤ 4) bound

''' + s[b:]
p.write_text(s)
