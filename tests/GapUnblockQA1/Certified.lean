import GapUnblockQA1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockQA1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockQA1 "article.tex" using GapUnblockQA1.Proofs
