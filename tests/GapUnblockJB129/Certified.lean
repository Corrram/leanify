import GapUnblockJB129.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB129.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB129 "article.tex" using GapUnblockJB129.Proofs
