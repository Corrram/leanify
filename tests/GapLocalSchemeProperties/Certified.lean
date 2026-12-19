import GapLocalSchemeProperties.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLocalSchemeProperties.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLocalSchemeProperties "article.tex" using GapLocalSchemeProperties.Proofs
