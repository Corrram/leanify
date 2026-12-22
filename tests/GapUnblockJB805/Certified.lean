import GapUnblockJB805.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB805.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB805 "article.tex" using GapUnblockJB805.Proofs
