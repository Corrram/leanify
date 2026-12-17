import GapUnblockJB84.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB84.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB84 "article.tex" using GapUnblockJB84.Proofs
