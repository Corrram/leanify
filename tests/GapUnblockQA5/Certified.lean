import GapUnblockQA5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockQA5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockQA5 "article.tex" using GapUnblockQA5.Proofs
