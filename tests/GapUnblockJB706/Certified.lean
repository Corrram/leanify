import GapUnblockJB706.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB706.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB706 "article.tex" using GapUnblockJB706.Proofs
