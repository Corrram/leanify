import GapReflectiveNaturalityComponent.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapReflectiveNaturalityComponent.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapReflectiveNaturalityComponent "article.tex" using GapReflectiveNaturalityComponent.Proofs
