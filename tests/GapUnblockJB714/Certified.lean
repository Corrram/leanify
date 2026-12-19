import GapUnblockJB714.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB714.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB714 "article.tex" using GapUnblockJB714.Proofs
