fn main() {
    let (r23, r24) = field_cut_area::lattice2d_phi4_ed::run_lattice2d_phi4();
    print!(
        "{}",
        field_cut_area::lattice2d_phi4_ed::format_summary(&r23, &r24)
    );
    if let Some(p) = std::env::args().nth(1) {
        field_cut_area::lattice2d_phi4_ed::write_plot_json(std::path::Path::new(&p), &r23, &r24)
            .expect("write plot json");
        eprintln!("Wrote plot JSON to {p}");
    }
}
