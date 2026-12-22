import GapUnblockJB284.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB284.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB284 "article.tex" using GapUnblockJB284.Proofs
