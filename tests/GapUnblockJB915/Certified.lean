import GapUnblockJB915.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB915.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB915 "article.tex" using GapUnblockJB915.Proofs
