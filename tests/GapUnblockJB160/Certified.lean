import GapUnblockJB160.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB160.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB160 "article.tex" using GapUnblockJB160.Proofs
