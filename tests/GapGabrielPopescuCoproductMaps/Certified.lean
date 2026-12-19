import GapGabrielPopescuCoproductMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGabrielPopescuCoproductMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGabrielPopescuCoproductMaps "article.tex" using GapGabrielPopescuCoproductMaps.Proofs
