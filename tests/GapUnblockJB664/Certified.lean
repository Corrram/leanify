import GapUnblockJB664.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB664.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB664 "article.tex" using GapUnblockJB664.Proofs
