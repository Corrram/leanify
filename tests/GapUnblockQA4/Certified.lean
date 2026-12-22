import GapUnblockQA4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockQA4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockQA4 "article.tex" using GapUnblockQA4.Proofs
