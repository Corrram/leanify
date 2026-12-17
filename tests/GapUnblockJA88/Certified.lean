import GapUnblockJA88.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA88.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA88 "article.tex" using GapUnblockJA88.Proofs
