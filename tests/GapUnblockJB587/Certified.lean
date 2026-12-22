import GapUnblockJB587.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB587.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB587 "article.tex" using GapUnblockJB587.Proofs
