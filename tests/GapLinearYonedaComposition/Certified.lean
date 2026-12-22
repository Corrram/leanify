import GapLinearYonedaComposition.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLinearYonedaComposition.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLinearYonedaComposition "article.tex" using GapLinearYonedaComposition.Proofs
