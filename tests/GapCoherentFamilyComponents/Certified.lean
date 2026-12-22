import GapCoherentFamilyComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoherentFamilyComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoherentFamilyComponents "article.tex" using GapCoherentFamilyComponents.Proofs
