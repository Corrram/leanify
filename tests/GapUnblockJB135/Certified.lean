import GapUnblockJB135.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB135.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB135 "article.tex" using GapUnblockJB135.Proofs
