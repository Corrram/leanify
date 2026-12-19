import GapUnblockJB494.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB494.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB494 "article.tex" using GapUnblockJB494.Proofs
