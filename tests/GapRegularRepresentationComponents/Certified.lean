import GapRegularRepresentationComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRegularRepresentationComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRegularRepresentationComponents "article.tex" using GapRegularRepresentationComponents.Proofs
