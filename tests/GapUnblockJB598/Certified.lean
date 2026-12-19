import GapUnblockJB598.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB598.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB598 "article.tex" using GapUnblockJB598.Proofs
