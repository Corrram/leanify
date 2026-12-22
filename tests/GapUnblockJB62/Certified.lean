import GapUnblockJB62.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB62.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB62 "article.tex" using GapUnblockJB62.Proofs
