import GapUnblockJB59.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB59.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB59 "article.tex" using GapUnblockJB59.Proofs
