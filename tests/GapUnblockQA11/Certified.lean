import GapUnblockQA11.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockQA11.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockQA11 "article.tex" using GapUnblockQA11.Proofs
