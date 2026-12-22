import GapCyclotomicFieldGenerators.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCyclotomicFieldGenerators.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCyclotomicFieldGenerators "article.tex" using GapCyclotomicFieldGenerators.Proofs
