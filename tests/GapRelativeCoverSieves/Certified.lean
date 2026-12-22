import GapRelativeCoverSieves.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRelativeCoverSieves.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRelativeCoverSieves "article.tex" using GapRelativeCoverSieves.Proofs
